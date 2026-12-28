"""Find which of the nine input launches need to move on the measured 8×4.

Use the same 312 clock checks and 25/1/0 ps reserves as timing_contract.
The 135 direct pad controls retain only the worst pin for each bound.
Apply each control to every pin, conservatively. The other 1,326 holds
have a specific pin and corner. Every offset is relative to the raw clock.
"""
import argparse
from collections import Counter

from streaming_8x4_tt_rehearsal import require
import timing_contract as gate
import timing_load as load
import timing_proof as proof
import timing_slots as slots
from timing_budget import PS
from timing_graph import FS


def spread(samples, same_row):
    return {key: (first[0], last[1]) for key, (first, last) in slots.envelope(samples, same_row).items()}


def grouped(arrivals, profiles, controls):
    """Get nine separate launch intervals before uncertainty and jitter."""
    require(arrivals.keys() == profiles.keys() and controls, "Incomplete pad checks")
    early = max(-h for h, _ in controls)
    late = min(s for _, s in controls)
    result = dict.fromkeys(slots.PORTS, (early, late))
    for key, (base, holds) in profiles.items():
        _, pin = key
        first, last = arrivals[key]
        low, high = result[pin]
        result[pin] = max(low, base - min(holds) - first*FS), min(high, (4000000 - last)*FS)
    return result


def prove_groups(samples, same_row, profiles, controls, bounds):
    """Use each actual arrival and hold in the kernel, including both profiles per slot."""
    lines, names = slots.channel_definitions(samples, profiles, same_row, FS, controls)
    groups, expected = [], []
    for i, pin in enumerate(slots.PORTS):
        group = [names[pvt, pin] for pvt in gate.tc.PVT] + [names[None]]
        groups.append(slots.group_program(group, *bounds[pin], suffix=str(i)))
        expected.append(f"'slotWindow{i}' depends on axioms: [propext, Classical.choice, Quot.sound]")
    prefix = "\n".join(lines) + "\n"
    code, log = proof.kernel(prefix + "\n".join(groups))
    require(code == 0 and log.strip().splitlines() == expected, "Unproved input limits: " + log[:500])
    # A common-offset check would miss this corruption when reset dominates.
    pin = "ui_in[2]"
    group = [names[pvt, pin] for pvt in gate.tc.PVT] + [names[None]]
    low, high = bounds[pin]
    bad = slots.group_program(group, low - 1, high).split("theorem slotWindow", 1)[0]
    code, log = proof.kernel(prefix + bad)
    require(code != 0 and log.count("error:") == 1 and "Tactic `decide` proved" in log and "is false" in log,
            "Invalid data bound accepted or wrong error: " + log[:500])


def windows(raw, jitter):
    """Nominal input windows with a fixed 250 ps clock uncertainty."""
    require(jitter >= 0, "Negative input error")
    return {pin: (lo + (250 + jitter)*PS, hi - jitter*PS) for pin, (lo, hi) in raw.items()}


def margins(intervals, offsets):
    require(offsets.keys() == intervals.keys() == set(slots.PORTS)
            and all(type(v) is int for v in offsets.values()), "Require all nine nominal offsets in ps")
    return {pin: min(offsets[pin]*PS - lo, hi - offsets[pin]*PS) for pin, (lo, hi) in intervals.items()}


def earliest(intervals):
    """Least nonnegative integer ps per input, or None when no such vector fits."""
    proposed = {pin: max(0, -(-lo // PS)) for pin, (lo, _) in intervals.items()}
    return proposed if min(margins(intervals, proposed).values()) >= 0 else None


def breakdown(samples, same_row, profiles, controls, offsets, jitter):
    """Count borrowed profiles by exact set of failing pins, with both variations required."""
    counts = Counter()
    for loc, sample in samples.items():
        if not same_row or loc[0] == slots.SELECTED[0]:
            arrivals = {key: (min(a, x), max(b, y)) for key, (a, b, x, y) in sample.items()}
            limits = grouped(arrivals, profiles, controls)
            room = margins(windows(limits, jitter), offsets)
            counts[tuple(p for p in slots.PORTS if room[p] < 0)] += 1
    return counts


def check(name, same_row, jitter=100, offsets=None, prove=True):
    samples = slots.benchmark()
    data = gate.inputs(samples, *gate.benchmark(name))
    chip, profiles, controls = data
    peak, cycle, low, high = gate.envelope(samples, same_row, data, prove)
    raw = grouped(spread(samples, same_row), profiles, controls)
    require((max(l for l, _ in raw.values()), min(h for _, h in raw.values())) == (low, high),
            "Independent input limits do not reproduce the shared launch interval")
    if prove:
        prove_groups(samples, same_row, profiles, controls, raw)
    clock = min(peak - 250*PS, 19750*PS - cycle)
    intervals = windows(raw, jitter)
    plan = earliest(intervals)
    aligned = dict.fromkeys(slots.PORTS, 0)
    selected = offsets if offsets is not None else (plan or aligned)
    room = margins(intervals, selected)
    results = breakdown(samples, same_row, profiles, controls, selected, jitter)
    require((min(room.values()) >= 0) == (set(results) == {()}), "Per-location checks disagree")
    shifted = [(selected[p]*PS - lo, hi - selected[p]*PS) for p, (lo, hi) in intervals.items()]
    gate.stress.native(((h - 250*PS, s + 19750*PS) for h, s in chip.values()), shifted)
    print(f"{name}, {'row' if same_row else 'all'} locations, 20 ns cycle, ±{jitter} ps input error.")
    print("Pin        nominal early (ps)     nominal late (ps)      test (ps)    remaining (ps)")
    for pin, (lo, hi) in intervals.items():
        print(f"{pin:10} {lo/PS:+18.8f} {hi/PS:+21.8f} {selected[pin]:14} {room[pin]/PS:+17.8f}")
    if plan is not None:
        print("Minimum nonnegative whole ps per input, subject to clock checks", *plan.values())
    else:
        print("No nonnegative integer offset vector fits.")
    at_zero = breakdown(samples, same_row, profiles, controls, aligned, jitter)
    print(f"At zero offset, {at_zero[()]}/{sum(at_zero.values())} locations fit all inputs.")
    for pins, count in at_zero.items():
        if pins:
            print(f"  {count:2} locations miss", ", ".join(pins))
    passed = min(clock, min(room.values())) >= 0
    print("PASS" if passed else "FAIL", f"Clock margin {clock/PS:+.8f} ps. "
          f"Selected input offsets fit {results[()]}/{sum(results.values())} sampled locations.")
    return passed


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", choices=gate.BENCHMARKS, required=True)
    parser.add_argument("--scope", choices=("row", "all"), default="all")
    parser.add_argument("--jitter-ps", type=int, default=100)
    parser.add_argument("--offsets-ps", nargs=9, type=int, metavar="PS",
                        help="Test rst_n then ui_in[0] through ui_in[7]. Default tests computed minima.")
    parser.add_argument("--fast", action="store_true", help="Omit kernel replay")
    parser.add_argument("--require-pass", action="store_true")
    args = parser.parse_args()
    offsets = load.by_input(args.offsets_ps) if args.offsets_ps else None
    passed = check(args.benchmark, args.scope == "row", args.jitter_ps, offsets, not args.fast)
    if args.require_pass and not passed:
        raise SystemExit("The tested offsets miss a timing constraint")
