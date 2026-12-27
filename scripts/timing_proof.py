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


def certify(folder, profile, out):
    report = read_json(folder / "report.json")
    require(report["schema"] == tb.SCHEMA and report["solver"] == digest(tb.SOLVER),
            "Different budget or executable")
    file_record(folder, "classes.tsv", report["table"])
    selected = tb.REPLAY[profile]
    table = folder / "classes.tsv"
    h, s = tb.query(table, selected)["worst"]
    peak = h[0] + selected[1] * tb.PS
    floor = (selected[0] - selected[1]) * tb.PS - s[0]
    actual = render(table.read_text(), selected, peak, floor)
    (out / "Certificate.lean").write_text(actual)
    subprocess.run(["lake", "build", MODULE], cwd=tc.ROOT, timeout=300, check=True)
    code, log = kernel(actual)
    (out / "proof.log").write_text(log)
    require(code == 0 and log.strip() == "'allClocks' depends on axioms: [propext, Classical.choice, Quot.sound]", "See proof.log")
    # Loosen the bound in both the statement and the claimed reduction
    # by one raw graph unit while keeping every measured row unchanged.
    bad = render(table.read_text(), selected, peak + 1, floor)
    code, error = kernel(bad)
    (out / "control.log").write_text(error)
    require(code != 0 and "Tactic `decide` proved" in error and "is false" in error, "Wrong upper bound escaped")
    write(out / "report.json", dict(schema="pinwheel.clock-proof.v1", budget=digest(folder / "report.json"),
                                     profile=profile, table=report["table"], units_per_ps=tb.PS,
                                     max_uncertainty=peak, min_period_minus_uncertainty=floor, hold=h, setup=s,
                                     artifacts={p.name: digest(p) for p in out.iterdir()}, qualified_timing=False))
    print(out, "uncertainty ceiling", peak / tb.PS, "ps. Cycle minus uncertainty", floor / tb.PS, "ps.")
    print(log.strip())


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--budget", required=True)
    parser.add_argument("--profile", choices=tb.REPLAY, default="edge")
    parser.add_argument("--tag", required=True)
    args = parser.parse_args()
    certify(tb.directory(args.budget), args.profile, tc.fresh(args.tag))
