"""First mixed-wire timing failure on a fixed 8×4, allowing the worst path to change.

The fraction t measures the shift from 5% to 6% derating of the macro.
The optional parent projections, intrinsic checks, drivers, loads and
clock budget remain fixed. Every time at t is an integer in graph units
multiplied by t.denominator. Reapply all port offsets after propagation.
"""
import argparse
from fractions import Fraction
import hashlib
import math
from pathlib import Path
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_mixed as mix
import timing_networks as nets
import timing_proof as proof
import timing_region as region
import timing_slots as slots

MODULE = "Pinwheel.Timing.Crossing"
BENCHMARKS = {
    "guard": "aa34ba32417406ca8b3bb590c9e6e28959167321c19ee6ef11cfbbf397ed1f43",
    "skew": "adc1ef19b7e744edeb00e2b76175b664f6a3cd49f0e7a3bcc0ff3a82c80f1d47",
}
# same row, nominal launch in fs, guard in ps, setup only
TESTS = {
    "row": (True, 0, 1, False),
    "later": (False, 250000, 1, False),
    "row-zero": (True, 0, 0, False),
    "later-zero": (False, 250000, 0, False),
    "setup": (True, 0, 0, True),
}
ZERO = (20000, 250, 0, 4000, 0, 4000)


def scale(raw, n, d):
    """Keep stock launch times, port checks and header for --partition.

    Scale every internal time, including both clock directions and both
    signed register checks. The native --budget pass handles the rest.
    """
    require(0 <= n <= d and d > 0, "Rate outside [5%, 6%]")
    rows = []
    for row in raw.splitlines(keepends=True):
        if row.startswith(("c\t", "a\t")):
            prefix, early, late = row.rsplit("\t", 2)
            x, r = divmod(int(early), 95)
            y, s = divmod(int(late), 105)
            require(r == s == 0 and 0 <= x <= y, "Unordered or inexact mixed arc")
            row = f"{prefix}\t{x * (95*d - n)}\t{y * (105*d + n)}\n"
        elif row.startswith("e\t"):
            prefix, hold, setup = row.rsplit("\t", 2)
            if int(prefix.split("\t")[-1]) != 0:
                row = f"{prefix}\t{int(hold) * d}\t{int(setup) * d}\n"
        else:
            require(row.startswith(("graph\t", "l\t")), "Unrecognized graph row")
        rows.append(row)
    return "".join(rows)


def native(args, text):
    return subprocess.run([tb.SOLVER, *args], input=text, text=True, capture_output=True, check=True, timeout=300)


def evaluate(hulls, n, d):
    """Recheck all endpoints and the scaled class translation in native Lean."""
    table, result = [], {}
    require(hulls.keys() == set(tc.PVT), "Incomplete corner graphs")
    for pvt, (graph, pins) in hulls.items():
        proc = native(["--partition", "/dev/stdin"], scale(graph, n, d))
        tb.project(proc.stdout, proc.stderr, pins, [])
        groups = tb.unpack(proc.stderr)
        for (src, dst), pair in groups.items():
            delta = tb.changes(tuple(x * d for x in ZERO), (src, dst))
            for i, (value, pin, start) in enumerate(pair):
                result[pvt, src, dst, i] = value + delta[i], pin, start
        table.extend(pvt + "\t" + line for line in proc.stderr.splitlines())
    params = [str(val * 1000 * d) for val in ZERO]
    proc = native(["--budget", "/dev/stdin", *params], "\n".join(table) + "\n")
    for before, after in zip(table, proc.stdout.splitlines(), strict=True):
        pvt, src, dst, count, *_ = before.split("\t")
        h, s = (result[pvt, src, dst, i] for i in (0, 1))
        limit = "-" if src == "internal" else str(-h[0])
        require(after.split("\t") == [pvt, src, dst, count, *map(str, h), *map(str, s), limit],
                "Native boundary translation disagrees")
    return result


def fixed(records, samples, rate):
    """Recover zero-minimum class scores at an existing integer percentage."""
    result = {}
    for (r, pvt, src, dst, i), (val, _, pin, start) in records.items():
        if r == rate:
            shift = region.charge(samples, pvt, src) if i == 0 else 0
            result[pvt, src, dst, i] = val - shift, pin, start
    return result


def charges(samples, test):
    """Keep both macro minima and all applicable parent launch checks."""
    row, offset, guard, setup = TESTS[test]
    envelope = slots.envelope(samples, row)
    result = {}
    for pvt in tc.PVT:
        shifts = region.shifts(samples, envelope, pvt, offset, 100000)
        for src, dst in tb.COUNTS:
            if not setup:
                delta = region.charge(samples, pvt, src) + shifts[src, dst][0]
                result[pvt, src, dst, 0] = delta - guard * tb.PS
            result[pvt, src, dst, 1] = -guard * tb.PS
    return result


def debited(table, cost, d):
    return {key: table[key][0] + d * shift for key, shift in cost.items()}


def locate(observe, keys):
    """A secant gives a safe candidate. Bisect if a change of winner made it loose.

    Accept only an attained zero, never a small numerical gap. At a kink
    exactly at zero the two sides can have unequal slopes. A second secant
    from within the safe side supplies an additional candidate in that case.
    """
    left, right = Fraction(0), Fraction(1)
    lo, hi = observe(left), observe(right)
    require(min(lo.values()) > 0 and min(hi.values()) < 0, "Missing strictly passing or failing endpoint")

    def root(l, u, a, b):
        x, y = Fraction(a, l.denominator), Fraction(b, u.denominator)
        return l + (u - l) * x / (x - y)

    def chord(l, u, a, b):
        return min(root(l, u, a[k], b[k]) for k in keys if b[k] < 0)

    for _ in range(32):
        trial = chord(left, right, lo, hi)
        probe = observe(trial)
        require(left < trial < right and min(probe.values()) >= 0, "Broken lower bound")
        if min(probe.values()) == 0:
            return trial
        mid = (left + right) / 2
        current = observe(mid)
        if min(current.values()) == 0:
            return mid
        if min(current.values()) > 0:
            # Continue each decreasing secant to zero. Concavity makes the
            # first such zero an upper bound if it lies in the bracket.
            candidates = [root(left, mid, lo[k], current[k]) for k in keys
                          if current[k] * left.denominator < lo[k] * mid.denominator and hi[k] < 0]
            cap = min(candidates, default=right)
            if cap < right:
                hi = observe(cap)
                require(min(hi.values()) <= 0 and mid < cap, "Broken upper bound")
                if min(hi.values()) == 0:
                    return cap
                right = cap
            left, lo = mid, current
        else:
            right, hi = mid, current
    raise ValueError("No exact crossing within replay budget")


def encode(hits):
    rows = []
    for test, (t, table) in hits.items():
        for key, data in sorted(table.items()):
            rows.append("\t".join(map(str, (test, t.numerator, t.denominator, *key, *data))))
    return "\n".join(rows) + "\n"


def check_slopes(probes):
    """The minimum of affine path scores has nonincreasing secant slopes."""
    require(probes and Fraction(0) in probes and Fraction(1) in probes, "Missing endpoint observations")
    times = sorted(probes)
    first = probes[Fraction(0)]
    require(all(rows.keys() == first.keys() for rows in probes.values()), "Different path classes")
    for k in first:
        scores = [Fraction(probes[t][k][0], t.denominator) for t in times]
        slopes = [(y - x) / (v - u) for x, y, u, v in zip(scores, scores[1:], times, times[1:])]
        require(all(x >= y for x, y in zip(slopes, slopes[1:])), "Increasing slope in mixed envelopes")


def parse(text, records, samples):
    """Require the full corner × launch × endpoint × check table for every test."""
    original, last = (fixed(records, samples, r) for r in (5, 6))
    pins = set(cap.pin_names())
    starts = {p[:-1] + "Q" for p in pins if p.endswith("/D")}
    hits = {}
    for line in text.splitlines():
        name, num, den, pvt, src, dst, mode, value, target, start = line.split("\t")
        n, d, score = int(num), int(den), int(value)
        key = pvt, src, dst, int(mode)
        pin, edge = target.rsplit("@", 1)
        require(name in TESTS and key in original and 0 < n < d and edge in ("0", "1")
                and pin in pins and (dst == "register") == pin.endswith("/D")
                and (start in starts if src == "internal" else start == src), "Wrong witness or fraction")
        t, table = hits.setdefault(name, (Fraction(n, d), {}))
        require((n, d) == (t.numerator, t.denominator) and key not in table, "Mixed fractions or repeated class")
        require((d-n) * original[key][0] + n * last[key][0] <= score, "Below the endpoint chord")
        table[key] = score, target, start
    require(hits.keys() == TESTS.keys() and all(t.keys() == original.keys() for _, t in hits.values()),
            "Missing test or class")
    probes = {Fraction(0): original, Fraction(1): last}
    for t, table in hits.values():
        require(probes.setdefault(t, table) == table, "Different observations at the same rate")
    check_slopes(probes)
    require(encode(hits) == text, "Noncanonical sample")
    return hits


def render(origin, edge, t, control=False):
    rows = ",\n   ".join(f"⟨{origin[k]}, {edge[k] - int(control)}⟩" for k in sorted(edge))
    a, b = t.numerator, t.denominator
    return f"""import {MODULE}
open Pinwheel.Timing.Crossing Pinwheel.Timing.Sensitivity
set_option maxRecDepth 4096

def table : List Reading :=
  [{rows}]

theorem exactEdge (paths : List Triple) (obs : Observed paths table {a} {b})
    (n d : Int) (hn : 0 ≤ n) (_hd : n ≤ d) :
    (∀ p ∈ paths, 0 ≤ p.atRate n d) ↔ n * {b} ≤ {a} * d := by
  exact closes_iff obs (by decide +kernel) (by decide) hn

#print axioms exactEdge
"""


def certificate(origin, edge, t):
    source = render(origin, edge, t)
    code, log = proof.kernel(source)
    require(code == 0 and log.strip() == "'exactEdge' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Kernel rejected exact crossing: " + log[:600])
    code, error = proof.kernel(render(origin, edge, t, control=True))
    require(code != 0 and "Tactic `decide` proved" in error
            and "boundary table = true" in error and "is false" in error, "Damaged rate table was accepted")
    return {"Certificate.lean": source, "proof.log": log, "control.log": error}


def analyze(hits, records, samples, fast):
    files, results = {}, {}
    reference = fixed(records, samples, 5)
    for name, (t, table) in hits.items():
        cost = charges(samples, name)
        origin = debited(reference, cost, 1)
        edge = debited(table, cost, t.denominator)
        k = min(edge, key=edge.get)
        require(min(origin.values()) > 0 and edge[k] == 0, "Not the first zero after a positive start")
        if not fast:
            for file, text in certificate(origin, edge, t).items():
                files[name + "-" + file] = text
        _, target, launch = table[k]
        results[name] = dict(numerator=t.numerator, denominator=t.denominator, corner=k[0],
                             check=("hold", "setup")[k[-1]], launch=launch, target=target)
    return results, files


def benchmark(name, fast=False):
    root = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file = name + "-crossing.tsv"
    file_record(root, file, BENCHMARKS[name])
    records, samples = mix.parse(nets.benchmark(name)), slots.benchmark()
    hits = parse((root / file).read_text(), records, samples)
    return analyze(hits, records, samples, fast)[0]


def sweep(hulls, records, samples):
    # Exercise the adapter at both endpoints with a nontrivial common
    # scale. Require the same class, pin, polarity and start in every case.
    cache = {}
    for i in (0, 1):
        t = Fraction(i)
        table = fixed(records, samples, 5 + i)
        scaled = {key: (7 * v, pin, start) for key, (v, pin, start) in table.items()}
        require(evaluate(hulls, i * 7, 7) == scaled, "Scaled replay changed a class or witness")
        cache[t] = table

    hits = {}
    for name in TESTS:
        cost = charges(samples, name)

        def observe(t):
            if t not in cache:
                print("Propagating", name, t, flush=True)
                cache[t] = evaluate(hulls, t.numerator, t.denominator)
            return debited(cache[t], cost, t.denominator)

        t = locate(observe, cost)
        hits[name] = t, cache[t]
        # Predict both sides at the resolution of an integer basis point
        # and run the full native graph there, before reducing the table.
        bp = math.floor(t * 100)
        for i in (bp, bp + 1):
            slack = min(observe(Fraction(i, 100)).values())
            require((slack >= 0) == (i == bp), "Native replay disagrees at adjacent basis points")
        print(name, "5 +", t, "percent", flush=True)
    check_slopes(cache)
    return encode(hits), [str(t) for t in cache]


def extract(folder, trial, dest, create):
    info = read_json(folder / "report.json")
    require(info["schema"] == "pinwheel.timing-networks.v1", "Expected mixed resistance extraction")
    sources = [tb.directory(k) for k in info["inputs"]]
    primary, = [p for p in sources if read_json(p / "report.json")["schema"] == "pinwheel.timing-mixed.v1"]
    hulls = {}
    nets.replay(folder, primary, trial, hulls=hulls)
    for pvt, (graph, _) in hulls.items():
        require(hashlib.sha256(graph.encode()).hexdigest() == info["graphs"]["5-" + pvt],
                "Different mixed graph")
    records = mix.parse((folder / "limits.tsv").read_text())
    samples = slots.benchmark()
    text, probes = sweep(hulls, records, samples)
    results, files = analyze(parse(text, records, samples), records, samples, False)
    files["limits.tsv"] = text
    for name, data in files.items():
        if create:
            with (dest / name).open("x") as out:
                out.write(data)
        require((dest / name).read_text() == data, "Different crossing evidence")
    require(digest(tb.SOLVER) == info["solver"], "Native solver changed")
    report = dict(schema="pinwheel.timing-crossing.v1", attempt=info["attempt"], solver=info["solver"],
                  source=digest(folder / "report.json"), slots=slots.SHA, results=results, probes=probes,
                  artifacts={name: digest(dest / name) for name in files}, qualified_timing=False)
    if create:
        write(dest / "report.json", report)
    require(read_json(dest / "report.json") == report, "Different first-crossing report")
    return results


def summary(name, results):
    for test, data in results.items():
        t = Fraction(data["numerator"], data["denominator"])
        print(f"{name:9} {test:12} {float(5+t):.9f}%  {data['check']:5}  "
              f"{data['launch']} -> {data['target']}   (5 + {t})%")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    command = parser.add_mutually_exclusive_group(required=True)
    command.add_argument("--benchmark", choices=BENCHMARKS)
    command.add_argument("--networks", help="Reopen the mixed-arc analysis of both wire extractions")
    parser.add_argument("--tag")
    parser.add_argument("--trial", type=Path)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--fast", action="store_true", help="Skip kernel checks for a tracked benchmark")
    args = parser.parse_args()
    if args.benchmark:
        require(not (args.tag or args.trial or args.recheck), "Unexpected arguments with --benchmark")
        results = benchmark(args.benchmark, args.fast)
    else:
        require(args.tag and args.trial and not args.fast, "Need a destination tag and extraction inputs")
        dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        results = extract(tb.directory(args.networks), args.trial.resolve(strict=True), dest, not args.recheck)
    print("Mixed wires. Row at 0 ps or all locations at +250 ps, ±100 ps. Guard 1 ps, zero for -zero and setup.")
    summary(args.benchmark or args.networks, results)


if __name__ == "__main__":
    main()
