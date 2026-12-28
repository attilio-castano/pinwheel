"""Stress the min I/O delays with stock derates and screen input delay chains.

Keep the stock driver, load, clock, derates and max delays. Change only the
min delays in a fresh copy. The external timing contract is unknown.
"""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_closure as tc
import timing_graph as tg
import timing_measure as tm

PROFILES = {"early": "0.2", "edge": "0.0"}
CHANNELS = {f"ui_in[{i}]" for i in range(8)}
# Net effect hypothesis per additional dlygate4sd3_1 on an input chain.
# Stock paths through existing cells guided the range. Always remeasure.
OPTIONS = {"keep": (0, 0), **{f"chain{i}": (190000 * i, 1200000 * i) for i in (1, 2, 3)}}
GUARD = 50000


def constraints(sdc, profile):
    for direction, ports, value in (("input", "$all_inputs_wo_clk_rst", PROFILES[profile]),
                                    ("output", "[all_outputs]", "0.2")):
        delay = "$" + direction + "_delay_value"
        original = f"set_{direction}_delay {delay} -clock $clocks {ports}"
        require(sdc.count(original) == 1, "Stock interface changed")
        two = (f"set_{direction}_delay -max {delay} -clock $clocks {ports}\n"
               + f"set_{direction}_delay -min {value} -clock $clocks {ports}")
        sdc = sdc.replace(original, two)
    return sdc


def derive(source):
    plan = read_json(source / "inputs/plan.json")
    tm.check_plan(plan, True)
    stock = (source / "inputs/librelane-base.sdc").read_text()
    tasks, texts = [], {}
    for profile in PROFILES:
        sdc = profile + ".sdc"
        texts[sdc] = constraints(stock, profile)
        for task in plan["tasks"]:
            name = task["name"]
            if not name.startswith("stock-"):
                continue
            env = task["env"].copy()
            require(env.pop("PINWHEEL_SDF") == name and env["_SDC_IN"] == "/work/librelane-base.sdc",
                    "Unexpected stock task")
            env["_SDC_IN"] = "/work/" + sdc
            tasks.append(dict(task, name=profile + name[5:], env=env))
    plan["tasks"] = tasks
    require(sorted(t["name"] for t in tasks) == sorted(p + "-" + c for p in PROFILES for c in tc.CORNERS),
            "Interface matrix changed")
    return plan, texts


def ports(text):
    """Keep noncritical input launches as well as controlling launches."""
    values = {"min": {}, "max": {}}
    unused = {f"uio_in[{i}]" for i in range(8)}
    for line in text.splitlines():
        if not line.startswith("PINWHEEL_COVERAGE_INPUT\t"):
            continue
        _, mode, port, end, slack = line.split("\t")
        require(mode in values and port not in values[mode], "Repeated input path")
        if port in tg.PORTS:
            require(end != "NONE", "Missing path from used port")
            values[mode][port] = end, tc.fs(slack)
        else:
            require(port in unused and (end, slack) == ("NONE", "NONE"), "Unexpected unused port")
            values[mode][port] = None
    require(all(row.keys() == tg.PORTS | unused for row in values.values()), "Incomplete input coverage")
    return {k: (*values["min"][k], values["max"][k][1]) for k in sorted(tg.PORTS)}


def choices(out, inputs, *, create):
    subset = {k: {p: row[p] for p in sorted(CHANNELS)} for k, row in inputs.items()}
    if create:
        tc.screen(out, subset, GUARD, OPTIONS, PROFILES)
    screen = read_json(out / "screen.json")
    require(screen["guard_fs"] == GUARD and screen["matrix_sha256"] == tc.matrix_hash(subset)
            and screen["assumptions_fs"] == {k: list(v) for k, v in OPTIONS.items()}, "Wrong input screen")
    for path, key in (("options.tsv", "options"), ("matrix.tsv", "input"), ("windows.tsv", "output")):
        file_record(out, path, screen[key + "_sha256"])
    cells = tc.verify_choices((out / "windows.tsv").read_text(), subset, OPTIONS, GUARD)
    require("none" not in cells.values(), "No input delay scheme")
    return {k: int(v[-1]) for k, v in cells.items() if v != "keep"}


def results(out, original, trial, edits):
    request, _ = tm.sta.authority(trial)
    matrix, checks = tm.observations(out, request, edits, PROFILES)
    inputs, report = {}, {}
    for key, case in matrix.items():
        _, corner = key.split("-", 1)
        stock = original["stock-" + corner]
        inputs[key] = ports((out / "results" / (key + ".log")).read_text())
        require(all(abs(case[k][2] - stock[k][2]) <= 5 and case[k][1] <= stock[k][1] + 5 for k in case),
                "Changed setup or increased slack under tighter min delays")
        for pin, (end, early, _) in inputs[key].items():
            require(end in case and case[end][1] <= early + 5, f"Invalid input destination on {pin}")
    for profile in PROFILES:
        data = {k: v for k, v in matrix.items() if k.startswith(profile + "-")}
        report[profile] = tc.summarize(data)
        subset = {k: inputs[k] for k in data}
        report[profile]["ports_fs"] = {p: [-need, room] for p in sorted(tg.PORTS)
                                        for need, room in [tc.margins(subset, p, 0)]}
    return matrix, checks, inputs, report


def copy_input(source, target):
    """Keep fresh independent copies, sharing immutable SPEF blocks when supported."""
    require(not target.exists() and not target.is_symlink(), "Staging over an existing input")
    if sys.platform == "darwin" and source.suffix == ".spef":
        # macOS cp -c uses clonefile and falls back to a regular copy.
        subprocess.run(["/bin/cp", "-c", source.absolute(), target.absolute()], check=True)
    else:
        shutil.copyfile(source, target)
    require(not target.is_symlink() and not target.samefile(source), "Shared input inode")


def stage_inputs(out, source, plan):
    """Copy the hashed top-level sandbox inputs for an isolated STA run."""
    root = out / "inputs"
    root.mkdir()
    (out / "results").mkdir()
    for path, sha in plan["inputs"].items():
        if Path(path).parent == Path("/work"):
            name = Path(path).name
            copy_input(source / "inputs" / name, root / name)
            file_record(root, name, sha)


def experiment(out, source, original, trial, edits, deps=None):
    """Repeat both early-input profiles on the supplied extracted chip."""
    create = deps is not None
    plan, texts = derive(source)
    root = out / "inputs"
    if create:
        stage_inputs(out, source, plan)
    require((root / "alternate.tcl").read_text() == tm.probe(), "Unexpected interface probe")
    for name, text in texts.items():
        if create:
            (root / name).write_text(text)
        require((root / name).read_text() == text, "Wrong minimum delays")
        plan["inputs"]["/work/" + name] = digest(root / name)
    if create:
        write(root / "plan.json", plan)
        tm.execute(out, deps, digest(root / "plan.json"))
    sha = digest(root / "plan.json")
    require(tm.validate_files(out, sha) == plan, "Wrong interface measurement plan")
    matrix, checks, inputs, report = results(out, original, trial, edits)
    return matrix, checks, inputs, report, sha


def evidence(out, source, review, trial, *, deps=None):
    original, _ = tg.inputs(source, review)
    create = deps is not None
    edits = [] if source == review else tm.stages(source.parent)
    matrix, checks, inputs, report, sha = experiment(out, source, original, trial, edits, deps)
    chains = choices(out, inputs, create=create)
    record = dict(schema="pinwheel.timing-interface.v1", source=digest(review / "report.json"),
                  original=tc.matrix_hash(original), matrix=tc.matrix_hash(matrix), plan=sha,
                  profiles=PROFILES, inputs=tc.matrix_hash(inputs), summary=report, chains=chains,
                  screen=digest(out / "screen.json"), qualified_timing=False,
                  logs={k: c["log_sha256"] for k, c in checks.items()})
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Interface evidence changed")
    return matrix, checks, inputs, record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--review")
    parser.add_argument("--tag", required=True)
    parser.add_argument("--trial", required=True, type=Path)
    parser.add_argument("--deps", type=Path, help="Run locally, omit to inspect an existing result")
    args = parser.parse_args()
    work, review = tc.BASE / args.attempt, tc.BASE / (args.review or args.attempt)
    out = tc.fresh(args.tag) if args.deps else tc.BASE / args.tag
    for path in (work, review, out):
        require(path.parent == tc.BASE and path.resolve() == path, "Invalid input tag")
    result = evidence(out, work / "timing" if args.review else work, review, args.trial.resolve(),
                      deps=args.deps.resolve() if args.deps else None)[-1]
    print(out, result["summary"], result["chains"])
