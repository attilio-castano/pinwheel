"""Replay nine archived OpenSTA corners and measure sensitivity to the TT constraints."""
import argparse
import fcntl
import math
from pathlib import Path
import re
import shutil
import uuid

import streaming_8x4_hold_cap_timing_coverage as coverage
from streaming_8x4_signoff_execute import owned_native
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_precheck import PDK, ROOT, TOP, VIEWS, release

AUTHORITY = {
    "request.json": "a9325c95cee847824d2903c2c4e264c9f51d8bd432e2c620f31ffa4a87a8d68d",
    "readback.json": "19892a8d2aba61b4d5c0ef8fa3bf8255bb154b39f6099f25eec2b8caeab2a88c",
    "probe.tcl": "9aa4256f766f4ab645a01145b95138eda6a455a9c5c457905642c05191643a7a",
}
BASE_SDC = "da0cc2a6ec6e8b3cf1ac6d35443171a0ecdf7bafca162f622b618e6b209185ad"
CONFIG = "f9704d951a85f4aeb24f2c26d0b3aff9cb98c3cab1c36a691dff7a38843447a1"
# Values from the Ciel sg13cmos5l_stdcell/config.tcl checked below.
STOCK = dict(CLOCK_PORT="clk", CLOCK_PERIOD="20.0", SYNTH_DRIVING_CELL="sg13cmos5l_buf_4/X",
             IO_DELAY_CONSTRAINT="20", CLOCK_UNCERTAINTY_CONSTRAINT="0.25", CLOCK_TRANSITION_CONSTRAINT="0.15",
             TIME_DERATING_CONSTRAINT="5", OUTPUT_CAP_LOAD="6.0", MAX_FANOUT_CONSTRAINT="10")
SCENARIOS = {
    "frozen": ("core.sdc", "20.0"),
    "slow_clock": ("core.sdc", "250.0"),
    "uncertainty": ("uncertainty.sdc", "20.0"),
    "slow_uncertainty": ("uncertainty.sdc", "250.0"),
    "derate": ("derate.sdc", "20.0"),
    "stock": ("librelane-base.sdc", "20.0"),
    # A sensitivity probe for a potential parent clock budget. This is
    # explicitly a deviation from the stock 250 ps, never a signoff waiver.
    "budget180": ("librelane-base.sdc", "20.0"),
}


def identity(row):
    return row["model"] + "-" + row["corner"]


def authority(trial):
    archive = trial / "timing-coverage-01"
    for name, sha in AUTHORITY.items():
        file_record(archive, name, sha)
    request, receipt = (read_json(archive / name) for name in ("request.json", "readback.json"))
    require(receipt["image"] == coverage.IMAGE and receipt["target_gds_sha256"] == release.GDS
            and receipt["target_odb_sha256"] == release.ODB
            and request["layout"]["netlist"]["sha256"] == VIEWS[TOP + ".v"]
            and len({identity(row) for row in request["cases"]}) == len(receipt["cases"]) == 9,
            "Wrong timing authority")
    require((archive / "probe.tcl").read_text() == coverage.TCL, "Unexpected coverage script")
    return request, receipt


def stage(out, trial, deps, request, receipt):
    root = out / "inputs"
    root.mkdir()
    (out / "results").mkdir()
    cfg = deps / "pdk" / PDK / "libs.tech/librelane/sg13cmos5l_stdcell/config.tcl"
    require(digest(cfg) == CONFIG, "Review PDK clock and IO defaults")
    file_record(deps, "librelane-base.sdc", BASE_SDC)
    for name, sha in VIEWS.items():
        file_record(deps / "views", name, sha)
    sta = receipt["tool"]["sha256"]
    inputs = {}
    for row in request["cases"]:
        require(row["sta_sha256"] == sta, "Mismatched STA tools")
        for name, sha in row["input_sha256"].items():
            require(inputs.setdefault(name, sha) == sha, "Conflicting timing inputs")
    for name, sha in inputs.items():
        if name.startswith("/nix/store/"):
            continue  # Checked in the native worker.
        relative = Path(name).relative_to("/work")
        dest = root / relative
        if name.endswith(".lib"):
            source = trial / "timing-intake-03/liberties" / dest.name
        elif name.endswith(".spef"):
            source = trial / "timing/run" / relative.relative_to("result")
        elif name == "/work/inputs/core.sdc":
            source = ROOT / "physical/streaming-tt.sdc"
        elif name == "/work/views/signoff-views/implemented.v":
            source = deps / "views" / (TOP + ".v")
        else:
            raise ValueError("Unexpected input " + name)
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(source, dest)
        require(digest(dest) == sha, "Wrong timing input " + name)
    core = (root / "inputs/core.sdc").read_text()
    require(core.count("set_clock_uncertainty 0.2 ") == 1, "Unexpected baseline uncertainty")
    (root / "inputs/uncertainty.sdc").write_text(core.replace("set_clock_uncertainty 0.2 ",
                                                             "set_clock_uncertainty 0.25 "))
    (root / "inputs/derate.sdc").write_text(core + "\nset_timing_derate -early 0.95\nset_timing_derate -late 1.05\n")
    shutil.copyfile(deps / "librelane-base.sdc", root / "inputs/librelane-base.sdc")
    (root / "probe.tcl").write_text(coverage.TCL)
    require(coverage.TCL.count("period] - 20.0") == 1, "Coverage clock check changed")
    (root / "alternate.tcl").write_text(coverage.TCL.replace("period] - 20.0", "period] - $::env(CLOCK_PERIOD)"))
    shutil.copyfile(Path(__file__).with_name("submission_sta_native.py"), root / "worker.py")
    for path in root.rglob("*"):
        if path.is_file():
            name = "/work/" + path.relative_to(root).as_posix()
            sha = digest(path)
            require(inputs.setdefault(name, sha) == sha, "Staged timing input changed")
    tasks = []
    for scenario, (sdc, period) in SCENARIOS.items():
        for row in request["cases"]:
            env = dict(row["env"])
            if sdc == "librelane-base.sdc":
                env.update(STOCK)
            if scenario == "budget180":
                env.update(CLOCK_UNCERTAINTY_CONSTRAINT="0.18")
            env.update(CLOCK_PERIOD=period, _SDC_IN="/work/inputs/" + sdc)
            tasks.append(dict(name=scenario + "-" + identity(row), env=env,
                              probe="probe.tcl" if scenario == "frozen" else "alternate.tcl"))
    write(root / "plan.json", dict(tasks=tasks, inputs=inputs, sta_sha256=sta))
    return digest(root / "plan.json")


def execute(out, lease):
    owner = str(uuid.uuid4())
    cmd = ["docker", "run", "--rm", "--pull", "never", "--name", "pinwheel-sta-" + owner[:8],
           "--label", "org.pinwheel.streaming8_owner=" + owner, "--network", "none",
           "--cpus", "1", "--memory", "3g", "--memory-swap", "3g", "--pids-limit", "256",
           "--read-only", "--tmpfs", "/tmp:rw,size=512m", "--cap-drop", "ALL",
           "--security-opt", "no-new-privileges",
           "--mount", f"type=bind,source={out / 'inputs'},target=/work,readonly",
           "--mount", f"type=bind,source={out / 'results'},target=/results",
           "--workdir", "/work", "--entrypoint", "python3", coverage.IMAGE, "-B", "/work/worker.py"]
    with lease.open("rb") as handle:
        fcntl.flock(handle, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not (lease.parent / "cleanup-unconfirmed.json").exists(), "Review prior cleanup")
        result = owned_native(cmd, out, owner, 1800)
    require(result["status"] == "completed" and result["exit_code"] == 0
            and result["container_termination"]["status"] == "absent", "OpenSTA execution failed")


def path_stats(log, mode, worst, long_period=False):
    paths = re.findall(rf"^PINWHEEL_COVERAGE_PATH\t{mode}\t(\S+)\t(\S+)$", log, re.M)
    values = {name: float(slack) for name, slack in paths}
    require(len(paths) == len(values) == 6051 and all(math.isfinite(v) for v in values.values()),
            "Expected 6051 distinct finite endpoint slacks per mode")
    endpoint = min(values, key=values.get)
    tolerance = 1e-6
    if long_period and mode == "max":
        require(220 < worst < 250, "Unexpected 250 ns setup range")
        tolerance += 2 ** (math.frexp(worst)[1] - 25)  # half a float step
    require(abs(values[endpoint] - worst) < tolerance, "Worst constrained path does not match global result")
    return dict(paths=len(paths), worst_ns=worst, endpoint=endpoint, violations=sum(v < 0 for v in values.values()))


def measure(path, row, expected, reference=None, *, long_period=False):
    text = path.read_text()
    if reference:
        require(digest(path) == reference["log"]["sha256"], "Restored STA log differs")
        worst = row["canonical_ws_ns"]
    else:
        # Stress cases have different constraints. Check their global extrema
        # against the independent per-endpoint enumeration before summarizing.
        values = re.findall(r"^PINWHEEL_ELECTRICAL_WS (min|max) (\S+)$", text, re.M)
        require(len(values) == 2 and set(dict(values)) == {"min", "max"}, "Missing native slacks")
        worst = {k: float(v) for k, v in values}
    parsed = coverage.parse_coverage(text, dict(row, canonical_ws_ns=worst), expected, long_period=long_period)
    if reference:
        require(parsed == reference["coverage"], "Archived coverage mismatch")
    data = parsed["constrained_path_coverage"]
    for mode in ("min", "max"):
        require(not data[mode]["consumed_inputs_without_path"]
                and not data[mode]["unexplained_endpoints_without_path"], "Lost timing coverage")
    pulse = parsed["pulse_width"]
    require(pulse["clock_pin_edges_checked"] == 12078 and not pulse["missing_clock_pin_edges"]
            and not pulse["violations"], "Clock pulse coverage failure")
    inputs = data["min"]["input_paths"]
    return dict(corner=identity(row), log_sha256=digest(path), hold=path_stats(text, "min", worst["min"]),
                setup=path_stats(text, "max", worst["max"], long_period), pulse_ns=pulse["worst_slack_ns"],
                input_hold_ns={k: r["slack_ns"] for k, r in inputs.items() if r is not None})


def readback(out, request, receipt):
    result = {}
    for scenario in SCENARIOS:
        rows = []
        for row, old in zip(request["cases"], receipt["cases"], strict=True):
            require(identity(row) == identity(old), "Wrong archive corner")
            path = out / "results" / (scenario + "-" + identity(row) + ".log")
            rows.append(measure(path, row, request["endpoint_expectations"], old if scenario == "frozen" else None,
                                long_period=SCENARIOS[scenario][1] == "250.0"))
        result[scenario] = dict(cases=rows, hold_ns=min(r["hold"]["worst_ns"] for r in rows),
                                setup_ns=min(r["setup"]["worst_ns"] for r in rows),
                                max_hold_violations=max(r["hold"]["violations"] for r in rows),
                                max_setup_violations=max(r["setup"]["violations"] for r in rows))
    for a, b in (("frozen", "slow_clock"), ("uncertainty", "slow_uncertainty")):
        for fast, slow in zip(result[a]["cases"], result[b]["cases"], strict=True):
            require(fast["hold"] == slow["hold"] and abs(
                slow["setup"]["worst_ns"] - fast["setup"]["worst_ns"] - 230.0) < 1e-4,
                "Unexpected response to a longer period")
    for default, probe in zip(result["stock"]["cases"], result["budget180"]["cases"], strict=True):
        for key in ("hold", "setup"):
            shift = probe[key]["worst_ns"] - default[key]["worst_ns"]
            require(abs(shift - 0.070) <= 5e-6, "Unexpected sensitivity to clock uncertainty")
    return result


def replay(out, trial, deps):
    request, receipt = authority(trial)
    out.mkdir(parents=True, exist_ok=False)
    plan = stage(out, trial, deps, request, receipt)
    execute(out, deps / "heavy.lock")
    require(digest(out / "inputs/plan.json") == plan, "STA plan changed during execution")
    results = readback(out, request, receipt)
    report = dict(schema="pinwheel.submission-sta.v1", plan_sha256=plan, target_gds_sha256=release.GDS,
                  image=coverage.IMAGE, tool_sha256=receipt["tool"]["sha256"], scenarios=results,
                  stock_sdc_sha256=BASE_SDC, stock_pdk_config_sha256=CONFIG, archive=AUTHORITY,
                  matching_archive_logs=9, qualified_timing=False, tapeout_ready=False)
    write(out / "readback.json", report)
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("trial", "deps", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    require(out.is_relative_to(ROOT / "build"), "Use a fresh build directory")
    result = replay(out, args.trial.resolve(strict=True), args.deps.resolve(strict=True))
    for scenario, row in result["scenarios"].items():
        print(scenario, {k: v for k, v in row.items() if k != "cases"})


if __name__ == "__main__":
    main()
