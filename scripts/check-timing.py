"""Build and test the native Lean loop and replay the tracked 8×4 timing proofs.

Uses the pinned Lean toolchain and Python. No private measurements, Docker,
PDK or Git checkout metadata required. This checks the models and their
negative controls. A negative chip margin is a valid regression result.
"""
import argparse
import subprocess
import sys

import timing_budget as budget
import timing_capacity as capacity
import timing_launch as launch
import timing_peer as peer
import timing_proof as proof
import timing_stress as stress
from streaming_8x4_tt_rehearsal import require
from timing_closure import ROOT


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    run("lake", "build", "timing_screen", "timing_graph", proof.MODULE, "Pinwheel.Timing.Sensitivity",
        "Pinwheel.Timing.Aperture", capacity.MODULE)
    run("lake", "env", "lean", "-DwarningAsError=true", "--run", "test/TimingClosure.lean")
    run(budget.SOLVER, "--test")
    run(sys.executable, "-B", "-m", "unittest", "discover", "-s", "test", "-p", "test_timing_*.py")
    budget.compare_benchmarks()
    print("\nKernel checks on the recorded 8×4 tables, all times in ps")
    require(stress.BENCHMARKS.keys() <= launch.BENCHMARKS.keys() <= budget.BENCHMARKS.keys() == peer.BENCHMARKS.keys(),
            "Orphaned chip benchmark")
    require("frozen" in capacity.BENCHMARKS and capacity.BENCHMARKS.keys() - {"frozen"} <= stress.BENCHMARKS.keys(),
            "Orphaned endpoint summary")
    for name in budget.BENCHMARKS:
        hi, lo, *_ = proof.check(budget.benchmark(name), budget.REPLAY["edge"])
        print(f"{name:9} macro edge         U + G ≤ {hi/budget.PS:.8f}, P − U − G ≥ {lo/budget.PS:.8f}")
        delay, change = peer.window(peer.check(peer.benchmark(name)))
        print(f"{name:9} five-cycle return  delay ≤ {delay/budget.PS:.8f}, stable through {change/budget.PS:.8f}")
        if name in launch.BENCHMARKS:
            limits, _ = launch.check(launch.benchmark(name))
            low, high = launch.range_fs(limits, 0, 0)
            print(f"{name:9} data and reset     {low/1000:.3f} + G + J ≤ launch ≤ {high/1000:.3f} − J")
        bounds = None
        if name in stress.BENCHMARKS:
            timing = stress.benchmark(name)
            bounds, _ = stress.check(timing)
            require(stress.fast(timing) == bounds, "Native and kernel clock or host bounds differ")
            peak, cycle, early, late = (x/1000 for x in bounds)
            print(f"{name:9} aligned, {len(timing.splitlines())} cases U + G ≤ {peak:.3f}, P − U − G ≥ {cycle:.3f}, "
                  f"U + G + J ≤ {early:.3f}, J ≤ {late:.3f}")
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
