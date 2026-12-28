"""Replay a complete pin trace through the guard-03 release netlist for rail analysis.

The trace specifies both drives and the expected observations. Regenerate all
internal activity from the selected implementation, including clock and reset.
"""
import argparse
from pathlib import Path
import shutil

from process_group import run_captured
import streaming_8x4_hold_cap_activity as activity
from streaming_8x4_hold_cap_workloads import EdgeTrace, restore_stimulus
import streaming_8x4_jane_street_behavior as behavior
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_package as package
from submission_precheck import CURRENT, GUARD, GUARD_VIEWS, PDK, TOP
from timing_closure import BASE, fresh

INVENTORY = "553766efc3fe426dec8948e5b209dc682957e68fa0eb16283f72aa0af7593b0a"
SIGNAL_CELLS = 44142
SCOPE = activity.SCOPE
TRACE = {
    "demo": (22323, "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c"),
    "reset-upload": (5681, "abf78b3faa4c30c6a67f58a2b5b62a262f256735e9e5709f8a84ba316f942677"),
}
OUTPUTS = ("wire.bin", "stimulus.txt", "bridge.sv", "instrumented.vvp", "instrumented-compile.log",
           "replay.log", "activity.vcd")


def inventory():
    path = BASE / ("views-" + GUARD) / "actual-signal"
    file_record(path, "inventory.json", INVENTORY)
    return read_json(path / "inventory.json")


def instrument():
    original = behavior.bridge_source(behavior.DEPTH)
    anchor = '    fd=$fopen("/dev/stdin","r");'
    require(original.count(anchor) == 1 and original.count("#10;") == 2, "Bridge input or clock changed")
    return original.replace(anchor, '    $dumpfile("activity.vcd");\n    $dumpvars(0,dut);\n'
                                    '    fd=$fopen("stimulus.txt","r");')


def observed(text, expected):
    values = [tuple(map(int, line.split()[1:])) for line in text.splitlines() if line.startswith("STREAM_QUAD ")]
    require(values == expected and values, "Instrumented public observations changed")


def verify(out, case):
    report = read_json(out / "report.json")
    waveform = report["waveform"]
    edges, trace = TRACE[case]
    require(report["schema"] == "pinwheel.guard-activity.v1" and report["design"] == GUARD
            and report["case"] == case and report["pins"] == GUARD_VIEWS and report["inventory"] == INVENTORY
            and report["models"] == behavior.PDK_MODELS and report["pdk"] == CURRENT.pdk
            and report["qualified"] is False and report["files"].keys() == set(OUTPUTS)
            and report["files"]["wire.bin"] == trace and report["verified_observations"] == edges
            and waveform["scope"] == "/".join(activity.SCOPE) and waveform["timescale_ps"] == 1
            and waveform["clock_rising_edges"] == edges and waveform["duration_ps"] == edges * activity.CYCLE_PS
            and waveform["actual_signal_pins_declared"] == 131655 and waveform["ff_signal_pins_declared"] == 24156,
            "Wrong workload, candidate or VCD coverage")
    for name, sha in report["files"].items():
        file_record(out, name, sha)
    require((out / "bridge.sv").read_text() == instrument(), "Unexpected simulation bridge")
    package.inputs(out / "candidate", GUARD)
    return report


def measure(out, case, asset, trace, deps):
    edges, expected_sha = TRACE[case]
    file_record(trace.parent, trace.name, expected_sha)
    package.prepare(asset, out / "candidate", GUARD)
    netlist = out / "candidate/release" / (TOP + ".v")
    models = (deps / "pdk" / PDK / "libs.ref/sg13cmos5l_stdcell/verilog").resolve(strict=True)
    require(behavior.model_revision(models) == CURRENT.pdk, "Wrong functional models")
    for name, sha in behavior.PDK_MODELS.items():
        file_record(models, name, sha)
    wire = out / "wire.bin"
    shutil.copyfile(trace, wire)
    record = dict(format=EdgeTrace.FORMAT, edges=edges, bytes=edges * activity.EDGE.size, sha256=expected_sha)
    expected = restore_stimulus(out / "stimulus.txt", dict(path=str(wire), sha256=expected_sha), record)
    tools = (deps / "tools/oss-cad-suite/bin").resolve(strict=True)
    compiler, vvp = (tools / name for name in ("iverilog", "vvp"))
    tool_hashes = {p.name: digest(p) for p in (compiler, vvp)}
    bridge = out / "bridge.sv"
    bridge.write_text(instrument())
    model, compilation = behavior.compile_model(compiler, out, "instrumented",
                                                [*(models / n for n in behavior.PDK_MODELS), netlist, bridge])
    require(not (out / "instrumented-compile.log").stat().st_size, "Review Icarus diagnostics")
    result = run_captured([str(vvp), str(model)], cwd=out, timeout=1200, log_path=out / "replay.log")
    require(result.returncode == 0 and not result.stderr, "Instrumented replay failed")
    observed(result.stdout, expected)
    waveform = activity.vcd_activity(out / "activity.vcd", inventory(), edges, signal_count=SIGNAL_CELLS)
    for name, sha in behavior.PDK_MODELS.items():
        file_record(models, name, sha)
    for name, sha in tool_hashes.items():
        file_record(tools, name, sha)
    write(out / "report.json", dict(schema="pinwheel.guard-activity.v1", design=GUARD, case=case,
          pins=GUARD_VIEWS, inventory=INVENTORY, pdk=CURRENT.pdk, models=behavior.PDK_MODELS, tools=tool_hashes,
          compilation=compilation, verified_observations=len(expected), waveform=waveform,
          files={p: digest(out / p) for p in OUTPUTS}, qualified=False))
    verify(out, case)
    print(case, edges, "matched public edges,", waveform["actual_signal_pins_declared"], "cell signal pins", out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=TRACE, required=True)
    parser.add_argument("--tag", required=True)
    for name in ("asset", "trace", "deps"):
        parser.add_argument("--" + name, type=Path, required=True)
    args = parser.parse_args()
    measure(fresh(args.tag), args.case, args.asset.resolve(strict=True), args.trace.resolve(strict=True),
            args.deps.resolve(strict=True))
