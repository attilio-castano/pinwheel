"""Emit a small kernel-checked clock envelope for the entire 8×4 class table.

The table's origin in the timing graph is checked separately in timing_assess.
Only integers and Booleans enter the generated term. No native decision oracle.
"""
import argparse
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc

MODULE = "Pinwheel.Timing.Envelope"


def params(values):
    return "⟨" + ", ".join(str(x * tb.PS) for x in values) + "⟩"


def render(text, selected, peak, cycle):
    rows = []
    for line in text.splitlines():
        corner, src, dst, _, h, _, _, s, _, _ = line.split("\t")
        require(corner in tc.CORNERS and (src, dst) in tb.COUNTS, "Unexpected class")
        kind = f"⟨{str(src != 'internal').lower()}, {str(dst == 'port').lower()}⟩"
        rows.append(f"⟨{kind}, ⟨{int(h)}, {int(s)}⟩⟩")
    require(len(rows) == len(tc.CORNERS) * len(tb.COUNTS), "Incomplete table")
    return program(rows, selected, peak, cycle)


def program(rows, selected, peak, cycle):
    rest = ",\n   ".join(rows[1:])
    return f"""import {MODULE}

open Pinwheel.Timing.Boundary Pinwheel.Timing.Envelope
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def baseline : Budget := {params(tb.STOCK)}
def boundary : Budget := {params(selected)}
def firstRow : Row := {rows[0]}
def otherRows : List Row :=
  [{rest}]

theorem limits : joint baseline boundary firstRow otherRows = ⟨{peak}, {cycle}⟩ := by
  decide +kernel

theorem allClocks (p u : Int) (g : Nat) :
    (∀ r ∈ firstRow :: otherRows, (r.atClock baseline boundary p u).Meets g) ↔
      u + g ≤ {peak} ∧ ({cycle} : Int) + u + g ≤ p := by
  rw [← joint_spec, limits]
  rfl

#print axioms allClocks
"""


def kernel(source):
    proc = subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--stdin"], input=source,
                          cwd=tc.ROOT, capture_output=True, text=True, timeout=90)
    return proc.returncode, proc.stdout + proc.stderr


def check(table, selected):
    """Check both the exact statement and its negative control without storing files."""
    h, s = tb.query(table, selected)["worst"]
    peak = h[0] + selected[1] * tb.PS
    floor = (selected[0] - selected[1]) * tb.PS - s[0]
    text = table.read_text()
    return peak, floor, h, s, verify(lambda bound: render(text, selected, bound, floor), peak)


def verify(make, peak):
    """Check the exact clock proof and reject the adjacent false claim."""
    actual = make(peak)
    code, log = kernel(actual)
    require(code == 0 and log.strip() == "'allClocks' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Kernel rejected certificate or unexpected axioms: " + log[:1500])
    # Loosen the claimed result by one raw graph unit with the same measurements.
    bad = make(peak + 1).split("\ntheorem allClocks", 1)[0]
    code, error = kernel(bad)
    require(code != 0 and "Tactic `decide` proved" in error and "is false" in error, "Wrong upper bound escaped")
    return {"Certificate.lean": actual, "proof.log": log, "control.log": error}


def certify(folder, profile, out, *, create=True):
    report = read_json(folder / "report.json")
    require(report["schema"] == tb.SCHEMA and report["solver"] == digest(tb.SOLVER),
            "Different budget or executable")
    file_record(folder, "classes.tsv", report["table"])
    if create:
        subprocess.run(["lake", "build", MODULE], cwd=tc.ROOT, timeout=300, check=True)
    peak, floor, h, s, replay = check(folder / "classes.tsv", tb.REPLAY[profile])
    for name, contents in replay.items():
        if create:
            (out / name).write_text(contents)
        require((out / name).read_text() == contents, "Clock proof changed: " + name)
    files = {n: digest(out / n) for n in replay}
    record = dict(schema="pinwheel.clock-proof.v1", budget=digest(folder / "report.json"), profile=profile,
                  table=report["table"], units_per_ps=tb.PS, max_uncertainty=peak,
                  min_period_minus_uncertainty=floor, hold=list(h), setup=list(s), artifacts=files, qualified_timing=False)
    if create:
        write(out / "report.json", record)
        print(out, "uncertainty ceiling", peak / tb.PS, "ps. Cycle minus uncertainty", floor / tb.PS, "ps.")
        print(replay["proof.log"].strip())
    require(read_json(out / "report.json") == record, "Different clock proof or inputs")
    return dict(passed=min(h[0], s[0]) >= 0, ceiling_ps=peak / tb.PS, cycle_minus_uncertainty_ps=floor / tb.PS)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--budget")
    group.add_argument("--benchmark", choices=tb.BENCHMARKS)
    parser.add_argument("--profile", choices=tb.REPLAY, default="edge")
    parser.add_argument("--tag")
    args = parser.parse_args()
    if args.benchmark:
        require(not args.tag, "A benchmark recheck stores no local run")
        peak, floor, _, _, logs = check(tb.benchmark(args.benchmark), tb.REPLAY[args.profile])
        print(args.benchmark, args.profile, "fixed arcs, guard g, in ps")
        print(f"U + g ≤ {peak / tb.PS:.8f} and P − U − g ≥ {floor / tb.PS:.8f}")
        print(logs["proof.log"].strip())
        print("Kernel rejected the incorrect upper bound.")
    else:
        require(args.tag, "Supply --tag with --budget")
        certify(tb.directory(args.budget), args.profile, tc.fresh(args.tag))
