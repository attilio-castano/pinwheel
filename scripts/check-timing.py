"""Build and test the native Lean loop and replay the tracked 8×4 timing proofs.

Uses the pinned Lean toolchain and Python. No private measurements, Docker,
PDK or Git checkout metadata required. This checks the models and their
negative controls. A negative chip margin is a valid regression result.
"""
import argparse
import subprocess
import sys

import timing_arrivals as arrivals
import timing_budget as budget
import timing_calibration as calibration
import timing_capacity as capacity
import timing_contract as contract
import timing_crossing as crossing
import timing_cut as cut
import timing_launch as launch
import timing_mixed as mixed
import timing_networks as networks
import timing_offset as private
import timing_peer as peer
import timing_phase as phase
import timing_ports as ports
import timing_proof as proof
import timing_region as regional
import timing_replay as replay
import timing_shield as shield
import timing_sites as sites
import timing_skew as skew
import timing_slots as slots
import timing_spillover as spillover
import timing_stress as stress
from streaming_8x4_tt_rehearsal import require
from timing_closure import ROOT


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def tracked_paths(name, text):
    pins = capacity.benchmark(name) if name in capacity.BENCHMARKS else None
    return stress.witnesses(text, points=pins, channels=launch.parse(launch.benchmark(name)))


def quick(period, uncertainty, guard, jitter, offset, mixed_guard=1, six_guard=0):
    """Use the two built solvers, without a CAD job, rebuild or proof elaboration."""
    require(period > 0 and min(uncertainty, guard, jitter, mixed_guard, six_guard) >= 0, "Invalid timing assumptions")
    require(budget.SOLVER.is_file() and (ROOT / ".lake/build/bin/timing_screen").is_file(),
            "Build both native programs first with python3 -B scripts/check-timing.py")
    if contract.BENCHMARKS:
        print(f"Combined model at {period} ps, U={uncertainty} ps, launch {offset} ±{jitter} ps.")
        print(f"Remaining ps after reserves of {guard} and {six_guard} ps at 5% and loaded 6%, "
              f"{mixed_guard} ps for mixed 5%.")
        print("Row and all refer to borrowed locations. Last column is the permitted nominal offset in ps.")
        for name in contract.BENCHMARKS:
            contract.compare(name, period=period, uncertainty=uncertainty, guard=guard, mixed_guard=mixed_guard,
                             six_guard=six_guard, jitter=jitter, offset=offset)
        print()
    budget.compare_benchmarks((period, uncertainty, 0, 4000, 0, 4000))
    if stress.BENCHMARKS:
        combined(period, uncertainty, guard, jitter, offset)
    profiles = slots.benchmark()
    print(f"\nData and reset only. Nominal offset {offset} ps, ±{jitter} ps, reserve {guard} ps.")
    print("Required nominal offset range (ps) under archived slot profiles. Actual placement still needed.")
    print("design           projected row              across rows")
    for name in launch.BENCHMARKS:
        choices = []
        observations = launch.parse(launch.benchmark(name))
        for same_row in (True, False):
            rows, _ = slots.translate(profiles, observations, slots.envelope(profiles, same_row))
            lo, hi = slots.input_interval(launch.limits(rows), uncertainty, guard, jitter)
            status = "in " if lo <= 1000 * offset <= hi else "out"
            span = f"[{lo/1000:.3f}, {hi/1000:.3f}]" if lo <= hi else "empty"
            choices.append(f"{span:>22} {status}")
        print(f"{name:10} {'  '.join(choices)}".rstrip())
    print("\nIndependent wire choices per arc. Baseline driver, 6 fF and a fixed ±100 ps launch range.")
    print("Raw slack before reserve. Rows marked 'both' include the alternate wire resistances.")
    print("design     wires      rate    hold (ps)    setup (ps)   controlling path")
    for name in mixed.BENCHMARKS:
        for wires, model in (("primary", mixed), ("both", networks)):
            if name not in model.BENCHMARKS:
                continue
            rows = mixed.parse(model.benchmark(name))
            for rate in sorted({key[0] for key in rows}):
                h, s = mixed.limits(rows, rate)
                hold = h[0] + (250 - uncertainty) * budget.PS
                setup = s[0] + (250 - uncertainty + period - 20000) * budget.PS
                kind, (_, _, target, start) = ("hold", h) if hold <= setup else ("setup", s)
                print(f"{name:10} {wires:9} {rate:3}% {hold/budget.PS:12.6f} {setup/budget.PS:13.6f}   "
                      f"{kind:5}  {start} -> {target}")
    print(f"\nBoth wire extractions with borrowed launches. Offset {offset} ± {jitter} ps.")
    print(f"Admissible offsets for the whole chip with {mixed_guard} ps mixed reserve and zero macro minima.")
    for name in networks.BENCHMARKS:
        regional.compare(name, profiles, mixed.parse(networks.benchmark(name)), fast=True, period=period,
                         uncertainty=uncertainty, guard=mixed_guard, jitter=jitter, offset=offset)
    if (period, uncertainty, jitter, offset) == (20000, 250, 100, 0) and guard - 25 == mixed_guard - 1 == six_guard:
        for name in sites.BENCHMARKS:
            limit, pin, plan = sites.check(*sites.benchmark(name), six_guard * 1000, prove=False)
            print(f"{name:9} row plan at −102 ps over 25/1/0 ps, site-limited extra ≤ {limit/1000:.3f} ps at {pin}, "
                  f"uncovered {sum(v == 'none' for v in plan.values())}")
    if (period, uncertainty, guard, mixed_guard, six_guard, jitter) == (20000, 250, 25, 1, 0, 100) and offset >= 0:
        for name in private.BENCHMARKS:
            points = private.benchmark(name)
            if offset * 1000 <= points[-1]:
                print(f"\n{name} independent D edits with intact and mixed reserves")
                private.summary(points, offset * 1000, fast=True)
    print("Local engineering models only. Use the full command for tests and kernel proofs.")


def combined(period, uncertainty, guard, jitter, offset):
    print(f"\nMeasured cases with {guard} ps reserve, pad launch {offset} ± {jitter} ps and alignment")
    print("Remaining ps after reserve. A negative value fails the requested budget.")
    print("design       cases     hold     setup    pad hold   pad late   result   allowed offset (ps)")
    args = period * 1000, uncertainty * 1000, guard * 1000, jitter * 1000
    limiting = []
    for name in stress.BENCHMARKS:
        text = stress.benchmark(name)
        bounds = stress.fast(text)
        paths = tracked_paths(name, text)
        room = stress.margin(bounds, *args, offset * 1000)
        key = min(room, key=room.get)
        limiting.append(f"{name:10} {key:12} {room[key] / 1000:+10.3f} ps   {paths[key]}")
        plan = stress.phase_plan(bounds, *args)
        interval = "alignment fails" if not plan else "none"
        if plan and plan["offsets"]:
            lo, hi = plan["offsets"]
            interval = f"[{lo/1000:.3f}, {hi/1000:.3f}]"
        status = "PASS" if min(room.values()) >= 0 else "FAIL"
        print(f"{name:10} {len(text.splitlines()):7} {room['hold']/1000:9.3f} {room['setup']/1000:9.3f}"
              f" {room['pad_hold']/1000:11.3f} {room['pad_latest']/1000:10.3f}   {status:6}   {interval}")
    print("\nSmallest remaining allowance and one controlling observation", *limiting, sep="\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick", action="store_true", help="Compare the routed chips with the built Lean binaries")
    defaults = dict(period=20000, uncertainty=250, guard=25, jitter=100, offset=0, mixed_guard=1, six_guard=0)
    for field, value in defaults.items():
        parser.add_argument("--" + field.replace("_", "-") + "-ps", type=int, dest=field, help=f"With --quick, default {value} ps")
    args = parser.parse_args()
    custom = {k: v for k, v in vars(args).items() if k in defaults and v is not None}
    if args.quick:
        quick(**(defaults | custom))
        return
    if custom:
        parser.error("Set --quick for custom budgets")
    run("lake", "build", "timing_screen", "timing_graph", "timing_skew", proof.MODULE, "Pinwheel.Timing.Sensitivity",
        "Pinwheel.Timing.Aperture", cut.MODULE, capacity.MODULE, "Pinwheel.Timing.Spillover",
        "Pinwheel.Timing.Mixed", "Pinwheel.Timing.Phase", "Pinwheel.Timing.Launch", private.MODULE,
        calibration.MODULE, crossing.MODULE, "Pinwheel.Timing.ClockError")
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "test/TimingClosure.lean")
    run(budget.SOLVER, "--test")
    run(ROOT / ".lake/build/bin/timing_skew", "--test")
    run(sys.executable, "-B", "-m", "unittest", "discover", "-s", "test", "-p", "test_timing_*.py")
    budget.compare_benchmarks()
    print("\nKernel checks on the recorded 8×4 tables, all times in ps")
    require(stress.BENCHMARKS.keys() <= launch.BENCHMARKS.keys() <= budget.BENCHMARKS.keys() == peer.BENCHMARKS.keys(),
            "Orphaned chip benchmark")
    require("frozen" in capacity.BENCHMARKS and capacity.BENCHMARKS.keys() - {"frozen"} <= stress.BENCHMARKS.keys(),
            "Orphaned endpoint summary")
    require(shield.BENCHMARKS.keys() <= mixed.BENCHMARKS.keys() <= cut.BENCHMARKS.keys()
            <= budget.BENCHMARKS.keys(), "Orphaned cut benchmark")
    require(spillover.BENCHMARKS.keys() <= cut.BENCHMARKS.keys(), "Orphaned resize result")
    require(phase.BENCHMARKS.keys() | networks.BENCHMARKS.keys() <= mixed.BENCHMARKS.keys(),
            "Orphaned phase or resistance result")
    require(shield.WIDE.keys() <= (networks.BENCHMARKS.keys() & shield.BENCHMARKS.keys()),
            "Orphaned joint resistance experiment")
    require(shield.ROW.keys() <= shield.WIDE.keys(), "Missing reference for the row screen")
    require(sites.BENCHMARKS.keys() <= shield.ROW.keys(), "Missing geometry reference")
    require(private.BENCHMARKS.keys() <= shield.WIDE.keys(), "Missing offset reference")
    require(contract.BENCHMARKS.keys() <= (stress.BENCHMARKS.keys() & networks.BENCHMARKS.keys()),
            "Missing loaded or mixed reference")
    require(calibration.BENCHMARKS.keys() <= shield.BENCHMARKS.keys(), "Orphaned calibration")
    require(replay.RUNS.keys() <= contract.BENCHMARKS.keys(), "Missing loaded timing comparison")
    require(arrivals.BENCHMARKS.keys() == {"guard"} and "guard" in replay.RUNS, "Missing arrival check")
    require(skew.BENCHMARKS.keys() <= replay.RUNS.keys(), "Missing replayed layout for phase bounds")
    require(contract.PATHS.keys() == contract.BENCHMARKS.keys(), "Missing combined timing witnesses")
    require(crossing.BENCHMARKS.keys() <= networks.BENCHMARKS.keys(), "Orphaned mixed crossing")
    arrivals.regress()
    profiles = slots.benchmark()
    for name in budget.BENCHMARKS:
        hi, lo, *_ = proof.check(budget.benchmark(name), budget.REPLAY["edge"])
        print(f"{name:9} macro edge         U + G ≤ {hi/budget.PS:.8f}, P − U − G ≥ {lo/budget.PS:.8f}")
        delay, change = peer.window(peer.check(peer.benchmark(name)))
        print(f"{name:9} five-cycle return  delay ≤ {delay/budget.PS:.8f}, stable through {change/budget.PS:.8f}")
        if name in launch.BENCHMARKS:
            limits, _ = launch.check(launch.benchmark(name))
            low, high = launch.range_fs(limits, 0, 0)
            for same_row in (True, False):
                slots.compare(profiles, name, same_row)
            print(f"{name:9} data and reset     {low/1000:.3f} + G + J ≤ launch ≤ {high/1000:.3f} − J")
        bounds = None
        if name in stress.BENCHMARKS:
            timing = stress.benchmark(name)
            tracked_paths(name, timing)
            bounds, _ = stress.check(timing)
            require(stress.fast(timing) == bounds, "Native and kernel clock or host bounds differ")
            peak, cycle, early, late = (x/1000 for x in bounds)
            print(f"{name:9} aligned, {len(timing.splitlines())} cases U + G ≤ {peak:.3f}, P − U − G ≥ {cycle:.3f}, "
                  f"U + G + J ≤ {early:.3f}, J ≤ {late:.3f}")
        if name in cut.BENCHMARKS:
            probes = cut.benchmark(name)
            cut.check(probes)
            six = cut.sections(probes)[6, True]
            _, s, _, b = cut.bounds(six)
            print(f"{name:9} slow 6% setup      required gain {max(0, -s)/budget.PS:.6f}, "
                  f"bypass bound {(b+cut.MARK)/budget.PS:.6f}")
        if name in spillover.BENCHMARKS:
            spillover.show(spillover.benchmark(name))
        if name in mixed.BENCHMARKS:
            mixed.summary(mixed.benchmark(name))
        if name in networks.BENCHMARKS:
            print(f"{name:9} including alternate resistance")
            classes = networks.benchmark(name)
            mixed.summary(classes)
            print("Joint nominal offsets for 1 ps mixed reserve, 0 ±100 ps at the pads, P=20 ns and U=250 ps")
            regional.compare(name, profiles, mixed.parse(classes))
        if name in crossing.BENCHMARKS:
            crossing.summary(name, crossing.benchmark(name))
        if name in phase.BENCHMARKS:
            phase.certify(phase.benchmark(name))
        if name in shield.BENCHMARKS:
            shield.certify(name)
        if name in shield.WIDE:
            shield.certify(name, True)
        if name in shield.ROW:
            shield.certify(name, True, row=True)
        if name in sites.BENCHMARKS:
            points, distances = sites.benchmark(name)
            limit, pin, _ = sites.check(points, distances, 0)
            print(f"{name:9} passive site screen   extra ≤ {limit/1000:.3f} ps at {pin}")
        if name in contract.BENCHMARKS:
            contract.compare(name, prove=True, details=True)
        if name in replay.RUNS:
            replay.describe(replay.windows(name, prove=True))
            require(ports.check(name, False), "Minimum launch plan failed on a replayed layout")
        if name in skew.BENCHMARKS:
            skew.benchmark(name)
        if name in private.BENCHMARKS:
            private.summary(private.benchmark(name))
        if name in calibration.BENCHMARKS:
            calibration.benchmark(name)
        if name in capacity.BENCHMARKS:
            points = capacity.benchmark(name)
            if bounds:
                capacity.reconcile(points, bounds)
            guard = 15000 if name == "frozen" else 30000
            cells, ideal, outputs, plan = capacity.check(points, guard)
            if name == "frozen":
                capacity.compact(plan)
            print(f"{name:9} register options   catalogue ≤ {cells[0]/1000:.3f}, ideal ≤ {ideal[0]/1000:.3f}, "
                  f"fixed output limit {outputs[0]/1000:.3f}")
    print("P is period, U uncertainty, G reserve, J pad timing error. The launch range alone covers input pins.")
    print("Portable checks passed, including the incorrect-bound controls. Physical qualification remains open.")


if __name__ == "__main__":
    main()
