"""Compare a routed timing derivative directly with the fixed release RTL."""
import argparse
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, require
from streaming_tt_signoff import write
import submission_equivalence as eq
from submission_package import source_inputs
import submission_shift_hold as shifts
import timing_closure as tc
import timing_readback


def verify(out, work, timing, deps):
    route = timing_readback.check(work, timing)
    netlist = work / "route/implemented.v"
    expected = route["hashes"]["implemented.v"]
    lib = timing / "inputs" / eq.LIBERTY
    suite = deps / "tools/oss-cad-suite"
    before = eq.tools(suite)
    pinned = source_inputs()
    require(digest(lib) == eq.LIB_SHA, "Liberty mismatch")
    eq.check_ff(lib)
    commands = eq.model_commands(eq.ROOT / "src", netlist, lib)
    eq.compare_models(out, suite, lib, *commands, instances_expected=route["instances"])
    monitor = shifts.monitor_model(out, deps, timing.parents[1] / "behavior", netlist, expected)
    file_record(timing.parents[1] / "shift", "activity.txt", monitor["activity"])
    require(digest(netlist) == expected and eq.tools(suite) == before and digest(lib) == eq.LIB_SHA
            and source_inputs() == pinned, "Logic verification inputs changed")
    write(out / "report.json", dict(schema="pinwheel.derivative-equivalence.v1", attempt=work.name,
                                    netlist=expected, tools=before, rtl=eq.RTL, liberty=eq.LIB_SHA,
                                    equivalent=True, states=eq.BITS, outputs=24, rejected=list(eq.CONTROLS),
                                    initialization_checked=True, reset_mutants_rejected=2, replay=monitor,
                                    artifacts={p.name: digest(p) for p in sorted(out.iterdir())},
                                    qualified_timing=False))
    print(out, "registers", eq.BITS, "public trace", monitor["public_trace"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--timing", required=True, type=Path)
    parser.add_argument("--deps", required=True, type=Path)
    args = parser.parse_args()
    work = tc.BASE / args.attempt
    require(work.resolve() == work and work.parent == tc.BASE, "Invalid route directory")
    verify(tc.fresh(args.tag), work, args.timing.resolve(), args.deps.resolve())
