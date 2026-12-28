"""Check a simultaneous timing budget on direct observations of the 8×4.

In the pad cases require both alignment and a launch offset D with an unknown
deviation of up to J fs on each data and reset channel. Keep the 4 ns maximum. G fs
of reserve is required on all setup and hold paths, including enable and
internal launches. Clock parameters are varied on the recorded fixed arcs.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_assess as ta
import timing_capacity as capacity
import timing_closure as tc
import timing_interface as ti
import timing_launch as launch
import timing_load as load
import timing_output as to
import timing_parent as tp
import timing_proof as proof

MACRO = ("stock", "early", "edge")
PROJECTED = ("aligned", "stress", "split", "mux", "muxstress")
EXTERNAL = (*PROJECTED, "pads", "muxpads")
GROUPS = (*MACRO, *("itf_" + k for k in MACRO), *PROJECTED, *to.PAIRS)
BENCHMARKS = {
    "skew": "8f9ef1c17450225277d3c1b8ab52bd99183efeaf300ffb6759adf0501fc87f44",
    "guard": "de6ee43336f6c274b52a423b927e116d3400cdf2bb78e6ca5e4068c15937f700",
    "widen": "98b3d6855e629b52fded0460230be8037e708bb8f78cd76e562e346069b8b274",
    "shield": "f14e8a26b3238c3ce210441de936f6f37ff8bbc5e54b2a6ad2e9944c5e009d53",
}


def benchmark(name):
    fixture = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    filename = name + "-stress.tsv"
    file_record(fixture, filename, BENCHMARKS[name])
    return (fixture / filename).read_text()


def sample(points, text, windows):
    """Keep one actual witness per constraint, with deterministic tie breaks."""
    hold, end = min((v[1], p) for p, v in points.items())
    setup, capture = min((v[2], p) for p, v in points.items())
    paths = points[end][0], end, capture
    if windows is None:
        return hold, setup, None, None, *paths, None, None, None
    ports = ti.ports(text)
    early, pin = min((ports[p][1], p) for p in tp.ORDER[1:])
    late, last = min((4_000_000 - max(windows[p]["latest"]), p) for p in tp.ORDER[1:])
    dest = ports[pin][0]
    require(early >= points[dest][1] - 5, "Input beats the hold minimum at its destination")
    return hold, setup, early, late, *paths, pin, dest, last


def data(work, host, resistance, pads, output, loads):
    bounds = read_json(pads / "prediction.json")["forecasts"]
    sources = {"stock": work / "timing", "early": host, "edge": host,
               "itf_stock": resistance / "timing", "itf_early": resistance / "interface",
               "itf_edge": resistance / "interface", **dict.fromkeys(PROJECTED, pads),
               **dict.fromkeys(to.PAIRS, output)}
    if loads:
        sources.update(dict.fromkeys(load.PROFILES, loads))
    lines, extrema = [], {}
    for name, folder in sources.items():
        for corner in tc.CORNERS:
            prefix = name if name in load.PROFILES else name.removeprefix("itf_")
            key = prefix + "-" + corner
            text = (folder / "results" / (key + ".log")).read_text()
            model = bounds["raw" if name == "aligned" else "stress"]
            windows = model["ports"][corner.split("-", 1)[1]] if name in EXTERNAL + load.PROFILES else None
            points = tc.read_case(text)
            for pin, (_, h, s) in points.items():
                low, high = extrema.get(pin, (h, s))
                extrema[pin] = min(h, low), min(s, high)
            row = sample(points, text, windows)
            lines.append("\t".join([name, corner, *("-" if n is None else str(n) for n in row)]))
    return "\n".join(lines) + "\n", capacity.pack(extrema)


def cases(text):
    rows, pads, paths = {}, {}, {}
    ends = set(capacity.pin_names())
    starts = {"ena", *tp.ORDER[1:], *(p[:-1] + "Q" for p in ends if p.endswith("/D"))}
    for line in text.splitlines():
        group, corner, hold, setup, early, late, src, dst, capture, pin, dest, last = line.split("\t")
        key = group, corner
        require(group in GROUPS + load.PROFILES and corner in tc.CORNERS and key not in rows, "Unexpected stress case")
        rows[key] = int(hold), int(setup)
        require(src in starts and dst in ends and capture in ends, "Unknown hold path or setup endpoint")
        paths[key] = src, dst, capture, pin, dest, last
        if group in EXTERNAL + load.PROFILES:
            require(pin in tp.ORDER[1:] and last in tp.ORDER[1:] and dest in ends, "Unknown pad witness")
            pads[key] = int(early), int(late)
            require(int(early) >= int(hold) - 5, "Input worse than global hold")
        else:
            require(early == late == pin == dest == last == "-", "Unexpected pad data on macro case")
    expected = GROUPS + load.PROFILES if any(k[0] in load.PROFILES for k in rows) else GROUPS
    require(len(rows) == len(expected) * len(tc.CORNERS), "Missing stress cases")
    return rows, pads, paths


def parse(text):
    return cases(text)[:2]


def witnesses(text, *, points=None, channels=None):
    """Cross-check compact observations, then name the active inequality for any budget."""
    rows, pads, paths = cases(text)
    if points is not None:
        capacity.reconcile(points, limits(rows, pads))
        for key, (h, s) in rows.items():
            _, end, capture, _, dest, _ = paths[key]
            require(points[end][0] <= h and points[capture][1] <= s
                    and (key not in pads or points[dest][0] <= pads[key][0] + 5), "Different pin minima")
    if channels is not None:
        for g in launch.GROUPS:
            for c in tc.CORNERS:
                key = g, c
                _, _, _, first, _, last = paths[key]
                checks = {p: channels[g + "-" + c, p] for p in tp.ORDER[1:]}
                require(pads[key] == tuple(map(min, zip(*checks.values(), strict=True)))
                        == (checks[first][0], checks[last][1]), "Different channel limits")
    result = {}
    for metric, values, i, columns in (("hold", rows, 0, (0, 1)), ("setup", rows, 1, (2,)),
                                        ("pad_hold", pads, 0, (3, 4)), ("pad_latest", pads, 1, (5,))):
        key = min(values, key=lambda k: values[k][i])
        witness = " -> ".join(paths[key][n] for n in columns)
        result[metric] = f"{witness}  {key[0]}  {key[1]}"
    return result


def limits(rows, pads):
    pair = [min(v[i] for v in table.values()) for table in (rows, pads) for i in (0, 1)]
    hold, setup, early, late = pair
    return (250000 + hold, 19750000 - setup, 250000 + early, late)


def margin(bounds, period, uncertainty, guard, jitter, offset=0):
    """Include zero in the tested interval even when the host shifts the whole launch."""
    require(period > 0 and min(uncertainty, guard, jitter) >= 0, "Invalid timing budget")
    ceiling, cycle, launch, latest = bounds
    early, late = max(0, jitter - offset), max(0, jitter + offset)
    return dict(hold=ceiling - uncertainty - guard, setup=period - cycle - uncertainty - guard,
                pad_hold=launch - uncertainty - guard - early, pad_latest=latest - late)


def phase_plan(bounds, period, uncertainty, guard, jitter):
    """Tight inclusive integer bounds, including zero launch as a control."""
    base = margin(bounds, period, uncertainty, guard, 0)
    require(jitter >= 0, "Negative launch deviation")
    if min(base.values()) < 0:
        return None
    a, b = base["pad_hold"], base["pad_latest"]
    low, high = jitter - a, b - jitter
    return dict(aligned=min(a, b), radius=(a + b) // 2, center=(b - a) // 2,
                offsets=(low, high) if low <= high else None)


def fast(text):
    """Run the same two joint intersections natively, without kernel startup."""
    rows, pads = parse(text)
    native(rows.values(), pads.values())
    return limits(rows, pads)


def native(chip, pad):
    """Check two nonempty intersections in their supplied units."""
    executable = tc.ROOT / ".lake/build/bin/timing_screen"
    require(executable.is_file(), "Build timing_screen first with lake build timing_screen")
    with tempfile.TemporaryDirectory() as scratch:
        options = Path(scratch) / "options.tsv"
        options.write_text("keep\t0\t0\n")
        for label, sequence in (("chip", chip), ("pad", pad)):
            table = list(sequence)
            require(table, "Empty timing intersection")
            cases = {str(i): {label: ("source", *pair)} for i, pair in enumerate(table)}
            matrix = Path(scratch) / (label + ".tsv")
            fields = [f"{h},{s}" for h, s in table]
            matrix.write_text("endpoint\t" + "\t".join(cases) + "\n" + label + "\t" + "\t".join(fields) + "\n")
            result = subprocess.run([executable, matrix, options, "0"], check=True, capture_output=True,
                                    text=True, timeout=30)
            tc.verify_choices(result.stdout, cases, {"keep": (0, 0)}, 0)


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

theorem simultaneous (p u : Int) (g early late : Nat) :
    ((∀ m ∈ chip :: chipTail, ∀ x, Effect.Covers ⟨250000 - u - g, 19750000 + u + g - p⟩ m x →
        x.Meets 0) ∧
     (∀ m ∈ pad :: padTail, ∀ x, Effect.Covers ⟨250000 - u - early - g, late⟩ m x →
        x.Meets 0)) ↔
    u + g ≤ {ceiling} ∧ {cycle} + u + g ≤ p ∧ u + g + early ≤ {launch} ∧ (late : Int) ≤ {latest} := by
  rw [← joint_robust, ← joint_robust, allChip, allPad, Window.accepts_iff, Window.accepts_iff]
  dsimp only
  omega

def coversHost (p u : Int) (g j : Nat) (d : Int) : Prop :=
    (∀ m ∈ chip :: chipTail, ∀ x, Effect.Covers ⟨250000 - u - g, 19750000 + u + g - p⟩ m x →
        x.Meets 0) ∧
    (∀ m ∈ pad :: padTail, ∀ x,
        Effect.Covers ⟨250000 - u - ((j : Int) - d).toNat - g, ((j : Int) + d).toNat⟩ m x →
        x.Meets 0)

theorem phase (p u : Int) (g j : Nat) (d : Int) :
    coversHost p u g j d ↔
    u + g ≤ {ceiling} ∧ {cycle} + u + g ≤ p ∧ u + g ≤ {launch} ∧ 0 ≤ ({latest} : Int) ∧
    (j : Int) - ({launch} - u - g) ≤ d ∧ d ≤ {latest} - (j : Int) := by
  refine (simultaneous p u g ((j : Int) - d).toNat ((j : Int) + d).toNat).trans ?_
  omega

theorem radius (p u : Int) (g j : Nat) :
    (∃ d, coversHost p u g j d) ↔
    u + g ≤ {ceiling} ∧ {cycle} + u + g ≤ p ∧ u + g ≤ {launch} ∧ 0 ≤ ({latest} : Int) ∧
    (j : Int) ≤ ({latest} + ({launch} - u - g)) / 2 := by
  simp only [phase]
  constructor
  · rintro ⟨d, h⟩
    omega
  intro h
  refine ⟨({latest} - ({launch} - u - g)) / 2, ?_⟩
  omega

#print axioms radius
"""


def check(text):
    rows, pads = parse(text)
    bounds = limits(rows, pads)
    source = render(rows, pads, bounds)
    status, log = proof.kernel(source)
    require(status == 0 and log.strip() == "'radius' depends on axioms: [propext, Classical.choice, Quot.sound]",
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


def validate_advance(text, result, advance=100000):
    """Reconcile the direct challenge with just the loaded rows of the main proof."""
    rows, pads = parse(text)
    keys = {k for k in rows if k[0] in load.PROFILES}
    require(keys and result["cases"] == len(keys) and result["endpoints"] == 6051 and advance > 0,
            "Expected an independent full-chip launch challenge")
    predicted = min(min(rows[k][0], pads[k][0] - advance) for k in keys)
    setup = min(rows[k][1] for k in keys)
    require(min(pads[k][1] for k in keys) >= advance, "Late launch not covered")
    require(abs(result["hold_fs"] - predicted) <= 5 and abs(result["setup_fs"] - setup) <= 5,
            "Shifted observations disagree with the joint table")
    return dict(earlier_fs=advance, cases=len(keys), predicted_fs=[predicted, setup],
                observed_fs=[result["hold_fs"], result["setup_fs"]],
                failing_hold_endpoints=result["failing_hold_endpoints"],
                failing_setup_endpoints=result["failing_setup_endpoints"])


def certify(score, projection, output, timing, trial, out, create, loads, assets, shifted=None):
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
    sources = [score, projection, output]
    if loads:
        load.challenge(work, host, output, resistance, assets, trial, loads, None)
        sources.append(loads)
    text, summary = data(work, host, resistance, projection, output, loads)
    witnesses(text, points=capacity.unpack(summary))
    response = None
    if shifted:
        require(loads, "Shifted results require the aligned output loads")
        direct = load.challenge(work, host, output, resistance, assets, trial, shifted, None, loads, 100000)
        response = validate_advance(text, direct)
        sources.append(shifted)
        print("Separate 100 ps challenge", response)
    bounds, files = check(text)
    files["stress.tsv"] = text
    files["pins.tsv"] = summary
    for name, value in files.items():
        path = out / name
        if create:
            path.write_text(value)
        require(path.read_text() == value, "Changed combined proof or table")
    record = dict(schema="pinwheel.timing-stress.v1", attempt=work.name, gds=report["checks"]["views"]["gds"],
                  evidence={p.name: digest(p / "report.json") for p in sources},
                  cases=len(text.splitlines()),
                  limits_fs=list(bounds), artifacts={n: digest(out / n) for n in files},
                  qualified_timing=False, tapeout_ready=False)
    if response:
        record["advance"] = response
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
    parser.add_argument("--load", help="Add both sets of mux return loads and wire models")
    parser.add_argument("--shifted", help="Also recheck the 72 loaded measurements with 100 ps earlier launches")
    parser.add_argument("--assets", type=Path, help="Directory of archived mux and shuttle runs for --load")
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--require-pass", action="store_true")
    parser.add_argument("--fast", action="store_true", help="Native Lean table checks only on a portable benchmark")
    parser.add_argument("--offset-ps", type=int, default=0, help="Also test this signed nominal pad launch with jitter")
    for name, default in (("period", 20000), ("uncertainty", 250), ("guard", 0), ("jitter", 0)):
        parser.add_argument("--" + name + "-ps", type=int, default=default)
    args = parser.parse_args()
    needed = (args.projection, args.output, args.tag, args.timing, args.trial)
    if args.benchmark:
        require(not any(needed) and not (args.recheck or args.load or args.assets or args.shifted), "No local runs with a portable benchmark")
        measurements = benchmark(args.benchmark)
        bounds = fast(measurements) if args.fast else check(measurements)[0]
    else:
        require(not args.fast, "Full assessment required for local measurements")
        require(all(needed), "Supply --projection, --output, --tag, --timing and --trial")
        require(bool(args.load) == bool(args.assets) and (not args.shifted or args.load),
                "Use --load and --assets together, required for --shifted")
        out = ta.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        bounds = certify(ta.directory(args.score), ta.directory(args.projection), ta.directory(args.output),
                         args.timing.resolve(strict=True), args.trial.resolve(strict=True), out, not args.recheck,
                         ta.directory(args.load) if args.load else None, args.assets,
                         ta.directory(args.shifted) if args.shifted else None)
    request = [x * 1000 for x in (args.period_ps, args.uncertainty_ps, args.guard_ps, args.jitter_ps)]
    room = margin(bounds, *request, args.offset_ps * 1000)
    passed = min(room.values()) >= 0
    if args.shifted and args.period_ps == 20000 and args.uncertainty_ps == 250 \
            and args.jitter_ps - args.offset_ps >= 100:
        direct = read_json(out / "report.json")["advance"]
        passed &= min(direct["observed_fs"]) >= args.guard_ps * 1000
    print("Fixed timing model.", "Native intersections checked. Kernel replay skipped." if args.fast else
          "Kernel verified the phase range and rejected both 1 fs relaxations.")
    for expr, bound in zip(("U + G ≤", "P − U − G ≥", "U + G + max(0,J−D) ≤", "max(0,J+D) ≤"), bounds, strict=True):
        print(expr, f"{bound / 1000:.3f} ps")
    plan = phase_plan(bounds, *request)
    if plan:
        print(f"Maximum J at D = 0 is {plan['aligned']} fs. At D = {plan['center']} fs it is {plan['radius']} fs.")
        print("Allowed D for this J (fs)", plan["offsets"] or "none")
    else:
        print("Alignment already fails. No offset can pass the combined test.")
    print("PASS" if passed else "FAIL", "remaining margin (fs)", room)
    paths = witnesses(measurements if args.benchmark else (out / "stress.tsv").read_text())
    for key in sorted(room, key=room.get):
        print(f"{key:12} {room[key] / 1000:+10.3f} ps  {paths[key]}")
    if args.require_pass:
        require(passed, "Simultaneous timing budget failed")
