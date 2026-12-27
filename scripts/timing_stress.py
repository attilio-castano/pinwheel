"""Check a simultaneous timing budget on direct observations of the 8×4.

In the pad cases the launch is nominally aligned, with an unknown deviation
of up to J fs on each data and reset channel. Keep the 4 ns maximum. G fs
of reserve is required on all setup and hold paths, including enable and
internal launches. Clock parameters are varied on the recorded fixed arcs.
"""
import argparse
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_assess as ta
import timing_closure as tc
import timing_interface as ti
import timing_output as to
import timing_parent as tp
import timing_proof as proof

MACRO = ("stock", "early", "edge")
PROJECTED = ("aligned", "stress", "split", "mux", "muxstress")
EXTERNAL = (*PROJECTED, "pads", "muxpads")
GROUPS = (*MACRO, *("itf_" + k for k in MACRO), *PROJECTED, *to.PAIRS)
BENCHMARKS = {}


def benchmark(name):
    fixture = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    filename = name + "-stress.tsv"
    file_record(fixture, filename, BENCHMARKS[name])
    return (fixture / filename).read_text()


def sample(text, windows=None):
    points = tc.read_case(text)
    hold, setup = (min(row[i] for row in points.values()) for i in (1, 2))
    if windows is None:
        return hold, setup, None, None
    ports = ti.ports(text)
    early = min(ports[pin][1] for pin in tp.ORDER[1:])
    late = 4_000_000 - max(max(windows[pin]["latest"]) for pin in tp.ORDER[1:])
    return hold, setup, early, late


def data(work, host, resistance, pads, output):
    bounds = read_json(pads / "prediction.json")["forecasts"]
    sources = {"stock": work / "timing", "early": host, "edge": host,
               "itf_stock": resistance / "timing", "itf_early": resistance / "interface",
               "itf_edge": resistance / "interface", **dict.fromkeys(PROJECTED, pads),
               **dict.fromkeys(to.PAIRS, output)}
    lines = []
    for name in GROUPS:
        for corner in tc.CORNERS:
            key = name.removeprefix("itf_") + "-" + corner
            text = (sources[name] / "results" / (key + ".log")).read_text()
            model = bounds["raw" if name == "aligned" else "stress"]
            windows = model["ports"][corner.split("-", 1)[1]] if name in EXTERNAL else None
            row = sample(text, windows)
            lines.append("\t".join([name, corner, *("-" if n is None else str(n) for n in row)]))
    return "\n".join(lines) + "\n"


def parse(text):
    rows, pads = {}, {}
    for line in text.splitlines():
        group, corner, hold, setup, early, late = line.split("\t")
        key = group, corner
        require(group in GROUPS and corner in tc.CORNERS and key not in rows, "Unexpected stress case")
        rows[key] = int(hold), int(setup)
        if group in EXTERNAL:
            pads[key] = int(early), int(late)
            require(int(early) >= int(hold) - 5, "Input worse than global hold")
        else:
            require(early == late == "-", "Unexpected pad data on macro case")
    require(len(rows) == len(GROUPS) * len(tc.CORNERS), "Missing stress cases")
    return rows, pads


def limits(rows, pads):
    pair = [min(v[i] for v in table.values()) for table in (rows, pads) for i in (0, 1)]
    hold, setup, early, late = pair
    return (250000 + hold, 19750000 - setup, 250000 + early, late)


def margin(bounds, period, uncertainty, guard, jitter):
    require(period > 0 and min(uncertainty, guard, jitter) >= 0, "Invalid timing budget")
    ceiling, cycle, launch, latest = bounds
    return dict(hold=ceiling - uncertainty - guard, setup=period - cycle - uncertainty - guard,
                pad_hold=launch - uncertainty - guard - jitter, pad_latest=latest - jitter)


def table(name, values):
    first, *rest = (f"⟨{h}, {s}⟩" for h, s in values)
    return f"""def {name} : Margin := {first}
def {name}Tail : List Margin := [{', '.join(rest)}]
"""


def render(rows, pads, bounds):
    ceiling, cycle, launch, latest = bounds
    return f"""import Pinwheel.Timing.Closure
open Pinwheel.Timing.Closure
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
deriving instance DecidableEq for Window

{table("chip", rows.values())}
{table("pad", pads.values())}
theorem allChip : joint 0 chip chipTail = ⟨{250000 - ceiling}, {19750000 - cycle}⟩ := by
  decide +kernel

theorem allPad : joint 0 pad padTail = ⟨{250000 - launch}, {latest}⟩ := by
  decide +kernel

theorem simultaneous (p u : Int) (g j : Nat) :
    ((∀ m ∈ chip :: chipTail, ∀ x, Effect.Covers ⟨250000 - u - g, 19750000 + u + g - p⟩ m x →
        x.Meets 0) ∧
     (∀ m ∈ pad :: padTail, ∀ x, Effect.Covers ⟨250000 - u - j - g, j⟩ m x →
        x.Meets 0)) ↔
    u + g ≤ {ceiling} ∧ {cycle} + u + g ≤ p ∧ u + g + j ≤ {launch} ∧ (j : Int) ≤ {latest} := by
  rw [← joint_robust, ← joint_robust, allChip, allPad, Window.accepts_iff, Window.accepts_iff]
  dsimp only
  omega

#print axioms simultaneous
"""


def check(text):
    rows, pads = parse(text)
    bounds = limits(rows, pads)
    source = render(rows, pads, bounds)
    status, log = proof.kernel(source)
    require(status == 0 and log.strip() == "'simultaneous' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Failed combined timing proof: " + log[:400])
    files = {"Certificate.lean": source, "proof.log": log}
    # Challenge each table separately by a single fs.
    for i, name in ((0, "chip"), (2, "pad")):
        bad = list(bounds)
        bad[i] += 1
        control = render(rows, pads, bad).split("theorem simultaneous", 1)[0]
        status, error = proof.kernel(control)
        require(status != 0 and "Tactic `decide` proved" in error and "is false" in error,
                "Incorrect bound accepted")
        files[name + "-control.log"] = error
    return bounds, files


def certify(score, projection, output, timing, trial, out, create):
    inputs = dict.fromkeys(("attempt", "review", "transitions", "tag", *ta.OPTIONAL))
    args = argparse.Namespace(**inputs, replay=score.name, timing=timing, trial=trial, require_all=True)
    report = ta.assess(args)
    work, review, host, budget, resistance = map(ta.directory, (args.attempt, args.review, args.interface,
                                                               args.budget, args.resistance))
    measured = to.experiment(output, work, review, host, budget, projection, trial, None)
    projected = read_json(projection / "report.json")
    require(projected["results"].keys() == set(tp.PROFILES) and measured["results"].keys() == to.PAIRS.keys()
            and all(v["electrical"] == 0 and v["pulse_ns"] > 0
                    for r in (projected, measured) for v in r["results"].values()),
            "Incomplete, electrically invalid or pulse width failure")
    text = data(work, host, resistance, projection, output)
    bounds, files = check(text)
    files["stress.tsv"] = text
    for name, value in files.items():
        path = out / name
        if create:
            path.write_text(value)
        require(path.read_text() == value, "Changed combined proof or table")
    record = dict(schema="pinwheel.timing-stress.v1", attempt=work.name, gds=report["checks"]["views"]["gds"],
                  evidence={p.name: digest(p / "report.json") for p in (score, projection, output)},
                  limits_fs=list(bounds), artifacts={n: digest(out / n) for n in files},
                  qualified_timing=False, tapeout_ready=False)
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Changed timing evidence")
    return bounds


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--benchmark", choices=BENCHMARKS)
    source.add_argument("--score", help="Complete macro assessment to replay")
    for name in ("projection", "output", "tag"):
        parser.add_argument("--" + name)
    for name in ("timing", "trial"):
        parser.add_argument("--" + name, type=Path)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--require-pass", action="store_true")
    for name, default in (("period", 20000), ("uncertainty", 250), ("guard", 0), ("jitter", 0)):
        parser.add_argument("--" + name + "-ps", type=int, default=default)
    args = parser.parse_args()
    needed = (args.projection, args.output, args.tag, args.timing, args.trial)
    if args.benchmark:
        require(not any(needed) and not args.recheck, "No local runs with a portable benchmark")
        bounds, _ = check(benchmark(args.benchmark))
    else:
        require(all(needed), "Supply --projection, --output, --tag, --timing and --trial")
        out = ta.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        bounds = certify(ta.directory(args.score), ta.directory(args.projection), ta.directory(args.output),
                         args.timing.resolve(strict=True), args.trial.resolve(strict=True), out, not args.recheck)
    room = margin(bounds, args.period_ps * 1000, args.uncertainty_ps * 1000, args.guard_ps * 1000, args.jitter_ps * 1000)
    passed = min(room.values()) >= 0
    print("Fixed timing model. Kernel verified both tables and rejected both 1 fs relaxations.")
    for expr, bound in zip(("U + G ≤", "P − U − G ≥", "U + G + J ≤", "J ≤"), bounds, strict=True):
        print(expr, f"{bound / 1000:.3f} ps")
    print("PASS" if passed else "FAIL", "remaining margin (fs)", room)
    if args.require_pass:
        require(passed, "Simultaneous timing budget failed")
