"""Certify the launch interval across the projected pad-to-mux cases.

All units are integer fs. In each row the lower constraint comes from
the timer's worst path from one port with aligned pad transitions. The
upper limit preserves the separate 4 ns macro input maximum. Setup,
enable, output paths and unaffected internal paths need their own checks.
"""
import argparse
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_closure as tc
import timing_ingress as ti
import timing_parent as tp
import timing_proof as proof

GROUPS = ("stress", "split", "muxstress", "mux")
BENCHMARKS = {
    "margin": "f8d02e253ecf50248253d931fe526245ae66bd00eaa4b40119c4bc084478863a",
    "return": "4e5a28918fe61c60cd3be1a6376fe5a03bfe67bef71d0ecf5da523aa01be14be",
    "aperture": "9bcb1d56ff9df676fe630e8a620313c1a4272d237098c909dc6376ecc39f96ff",
    "drive": "87b96e853b613c47e67bacbc55e1a8388e368d16f83a2e305d2bf25eddeb628c",
    "widen": "2315b7a13b43e814144c2eb25466118ef611024c9cc4f62823eb90297d12e2d0",
    "skew": "907afd9db86f794fc371fea2750dc6d89451086f05db092fe53381b4c9ae3aed",
    "guard": "433d9af790a82297993b85cf6a0887091226d64ee6b3c63eb379215cecde086c",
    "shield": "9f5a4f166d8b53695d91e9fc0b09e8b0442e0176fc1e2b706f21bcf94773c1ab",
}


def benchmark(name):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    filename = name + "-launch.tsv"
    file_record(folder, filename, BENCHMARKS[name])
    return (folder / filename).read_text()


def observations(raw, forecasts):
    lines = []
    for group in GROUPS:
        for c in tc.CORNERS:
            key = group + "-" + c
            for pin in tp.ORDER[1:]:
                _, hold, setup = raw[key][pin]
                require(setup >= 0, "A phase restriction cannot waive setup")
                bound = forecasts["stress"]["ports"][c.split("-", 1)[1]][pin]
                latest = 4_000_000 - max(bound["latest"])
                lines.append(f"{key}\t{pin}\t{hold}\t{latest}")
    return "\n".join(lines) + "\n"


def parse(text):
    expected = {(group + "-" + c, pin) for group in GROUPS for c in tc.CORNERS for pin in tp.ORDER[1:]}
    rows = {}
    for line in text.splitlines():
        case, pin, hold, latest = line.split("\t")
        require((case, pin) in expected and (case, pin) not in rows, "Unexpected or repeated port check")
        rows[case, pin] = int(hold), int(latest)
    require(rows.keys() == expected, "Missing projected port case")
    return rows


def limits(rows):
    low = min(rows, key=lambda k: rows[k][0])
    high = min(rows, key=lambda k: rows[k][1])
    return dict(earliest_fs=-rows[low][0], latest_fs=rows[high][1], controlling=[list(low), list(high)])


def range_fs(result, jitter, guard):
    require(min(jitter, guard) >= 0, "Negative jitter or input guard")
    return result["earliest_fs"] + jitter + guard, result["latest_fs"] - jitter


def render(rows, lo, hi):
    items = [f"⟨{h}, {s}⟩" for h, s in rows.values()]
    tail = ",\n   ".join(items[1:])
    return f"""import Pinwheel.Timing.Closure
open Pinwheel.Timing.Closure
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

deriving instance DecidableEq for Window

def first : Margin := {items[0]}
def rest : List Margin :=
  [{tail}]

theorem measured : joint 0 first rest = ⟨{lo}, {hi}⟩ := by
  decide +kernel

theorem launchWindow (d : Int) (jitter guard : Nat) :
    (∀ m ∈ first :: rest, ∀ after, Effect.Covers ⟨d - jitter - guard, d + jitter⟩ m after →
      after.Meets 0) ↔ ({lo} : Int) + guard + jitter ≤ d ∧ d + jitter ≤ {hi} := by
  rw [← joint_robust, measured, Window.accepts_iff]
  dsimp only
  omega

#print axioms launchWindow
"""


def check(text):
    rows = parse(text)
    result = limits(rows)
    lo, hi = range_fs(result, 0, 0)
    code = render(rows, lo, hi)
    status, log = proof.kernel(code)
    require(status == 0 and log.strip() == "'launchWindow' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Pad-window certificate failed: " + log[:500])
    # A 1 fs looser requirement cannot certify this same data.
    bad = render(rows, lo - 1, hi).split("theorem launchWindow", 1)[0]
    status, error = proof.kernel(bad)
    require(status != 0 and "Tactic `decide` proved" in error and "is false" in error,
            "Unexpected disposition of negative control")
    return result, {"Certificate.lean": code, "proof.log": log, "control.log": error}


def certify(out, work, review, host, budget, projection, trial, *, create):
    raw = ti.measured(projection, work, review, host, budget, trial)
    forecasts = read_json(projection / "prediction.json")["forecasts"]
    baseline = read_json(projection / "report.json")["results"]
    require(all(r["electrical"] == 0 and r["pulse_ns"] > 0 and r["setup_fs"] >= 0 for r in baseline.values()),
            "Check setup, pulse and electrical results separately")
    data = observations(raw, forecasts)
    result, files = check(data)
    files["launch.tsv"] = data
    for name, contents in files.items():
        if create:
            (out / name).write_text(contents)
        require((out / name).read_text() == contents, "Changed projection certificate")
    record = dict(schema="pinwheel.launch-proof.v1", attempt=work.name, projection=digest(projection / "report.json"),
                  inputs=tc.matrix_hash(raw), results=result, artifacts={k: digest(out / k) for k in files},
                  qualified_timing=False)
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Changed launch results")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--benchmark", choices=BENCHMARKS)
    group.add_argument("--attempt")
    for name in ("review", "interface", "budget", "projection", "tag"):
        parser.add_argument("--" + name)
    parser.add_argument("--trial", type=Path)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--jitter-ps", type=int, default=0, help="Bound the early and late deviations independently")
    parser.add_argument("--guard-ps", type=int, default=0, help="Reserve this much hold margin at the inputs")
    args = parser.parse_args()
    needed = (args.review, args.interface, args.budget, args.projection, args.tag, args.trial)
    if args.benchmark:
        require(not any(needed) and not args.recheck, "No local run with a portable benchmark")
        result, _ = check(benchmark(args.benchmark))
    else:
        require(all(needed), "Supply review, interface, budget, projection, trial and tag")
        root = tp.tb.directory
        folder = root(args.tag) if args.recheck else tc.fresh(args.tag)
        result = certify(folder, root(args.attempt), root(args.review), root(args.interface), root(args.budget),
                         root(args.projection), args.trial.resolve(strict=True), create=not args.recheck)
    lower, upper = range_fs(result, args.jitter_ps * 1000, args.guard_ps * 1000)
    print("Pad-to-slot stress. Kernel checked both bounds and rejected a 1 fs relaxation.")
    print("Earliest and latest limits from", result["controlling"])
    if lower > upper:
        print("Empty launch interval", lower, ">", upper, "fs")
    else:
        print(f"Launch in [{lower / 1000:.3f}, {upper / 1000:.3f}] ps relative to the board clock.")
