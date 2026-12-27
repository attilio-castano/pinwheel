"""Certify the exact first derate crossing on a measured fixed-delay graph.

This is conditional on complete endpoint coverage, exact summaries and
the affine path model. The reduced proof input excludes every endpoint
that remains safe throughout the interval by nonnegative end values.
"""
import argparse

from streaming_8x4_tt_rehearsal import digest, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_derate as td
import timing_proof as proof


def render(triples, numerator, denominator):
    """Only integer literals from the measurements enter the statement."""
    rows = ",\n   ".join("⟨" + ", ".join(str(int(x)) for x in t) + "⟩" for t in triples)
    common = f"""import Pinwheel.Timing.Sensitivity
open Pinwheel.Timing.Sensitivity
set_option maxHeartbeats 2000000

def atRisk : List Triple :=
  [{rows}]

"""
    steps = ("simp [atRisk, Triple.atRate, Int.sub_mul]" if triples else "simp [atRisk]")
    positive = common + f"""theorem rateLimit (cs : List Check) (obs : ∀ c ∈ cs, c.valid)
    (data : critical cs = atRisk) (n d : Int) (hn : 0 ≤ n) (hd : n ≤ d) :
    (∀ c ∈ cs, c.closes n d) ↔ n * {denominator} ≤ d * {numerator} := by
  rw [critical_iff cs obs hn hd, data]
  {steps}
  omega

#print axioms rateLimit
"""
    # With no exposed endpoint there is no failing control inside this interval.
    negative = common + f"""example : ∀ t ∈ atRisk, 0 ≤ t.atRate {numerator + 1} {denominator} := by
  decide +kernel
"""
    return positive, negative if triples else None


def certificate(rows, base=7):
    limit = td.boundary(rows, base)
    critical = {k: v for k, v in sorted(rows.items()) if v[2] < 0}
    require(all(a + c == 2 * b for a, b, c in critical.values()), "An exposed path changed slope")
    numerator, denominator = limit.get("numerator", 1), limit.get("denominator", 1)
    source, control = render(critical.values(), numerator, denominator)
    code, log = proof.kernel(source)
    require(code == 0 and log.strip() in {"'rateLimit' depends on axioms: [propext, Classical.choice, Quot.sound]",
                                       "'rateLimit' depends on axioms: [propext, Quot.sound]"},
            "Unverified crossing: " + log[:1000])
    files = {"Certificate.lean": source, "proof.log": log}
    if control:
        code, error = proof.kernel(control)
        require(code != 0 and "Tactic `decide` proved" in error and "is false" in error, "False passing point")
        files.update({"Control.lean": control, "control.log": error})
    return limit, files


def prove(folder, out, create):
    record = read_json(folder / "forecast.json")
    require(record["schema"] == "pinwheel.derate.v1" and record["solver"] == digest(tb.SOLVER),
            "Unexpected source")
    results = {}
    base = td.center(record["tests"])
    for mode, rows in zip(("hold", "setup"), td.chords(folder, record["tests"]), strict=True):
        limit, files = certificate(rows, base)
        target = out / mode
        if create:
            target.mkdir()
        for name, text in files.items():
            if create:
                (target / name).write_text(text)
            require((target / name).read_text() == text, "Derate proof changed")
        results[mode] = dict(limits=limit, artifacts={k: digest(target / k) for k in files})
        print(mode, limit, files["proof.log"].strip())
    result = dict(schema="pinwheel.derate-proof.v1", forecast=digest(folder / "forecast.json"),
                  results=results, qualified_timing=False)
    if create:
        write(out / "report.json", result)
    require(read_json(out / "report.json") == result, "Changed derate certificate")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--forecast", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    prove(tb.directory(args.forecast), tb.directory(args.tag) if args.recheck else tc.fresh(args.tag), not args.recheck)
