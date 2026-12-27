"""Measure the zero output minimum independently of the input experiments.

The zero minimum removes 200 ps of output hold slack. Check this translation
at every port and ensure it has no effect on register holds or any setup.
Do not change the 4 ns maximum, period, uncertainty or internal derating.
"""
import argparse
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_interface as ti
import timing_measure as tm
import timing_parent as tp

PAIRS = {"zero": "edge", "pads": "stress", "muxpads": "muxstress"}
OUTPUTS = {f"{port}[{i}]" for port, n in (("uo_out", 6), ("uio_oe", 3), ("uio_out", 3)) for i in range(n)}
GUARD = 25000
OPTIONS = {"keep": (0, 0), "one": (210000, 1200000), "two": (420000, 2400000)}


def constraints(base):
    prev = "set_output_delay -min 0.2 -clock $clocks [all_outputs]"
    require(base.count(prev) == 1, "Expected a 200 ps output minimum")
    return base.replace(prev, prev.replace("0.2", "0.0"))


def derive(host, pads, profiles):
    original = read_json(host / "inputs/plan.json")
    source = {t["name"]: t for folder in (host, pads) for t in read_json(folder / "inputs/plan.json")["tasks"]}
    jobs, texts = [], {}
    for profile in profiles:
        key = PAIRS[profile]
        for corner in tc.CORNERS:
            task = source[key + "-" + corner]
            env = task["env"].copy()
            folder = host if key == "edge" else pads
            before = Path(env["_SDC_IN"]).name
            name = profile + "-" + corner + ".sdc"
            texts[name] = constraints((folder / "inputs" / before).read_text())
            env["_SDC_IN"] = "/work/" + name
            # The pad study also records individual reset cones. Use the
            # regular host probe here for identical endpoint observations.
            require(task["probe"] in ("alternate.tcl", "reset.tcl"), "Unexpected port probe")
            jobs.append(dict(task, name=profile + "-" + corner, env=env, probe="alternate.tcl"))
    return dict(original, tasks=jobs), texts


def compare(before, after):
    require(before.keys() == after.keys() and {k for k in before if not k.endswith("/D")} == OUTPUTS,
            "Unexpected register or output set")
    return max(max(abs(after[p][1] - h + (200000 if p in OUTPUTS else 0)), abs(after[p][2] - s))
               for p, (_, h, s) in before.items())


def bank(matrix):
    """Represent equal-depth chains on the output group by its two margins.

    Different pins can control hold and setup. The physical test must
    still check all pins since equal cells need not have equal delays.
    """
    return {k: {"outputs": ("bank", min(row[p][1] for p in OUTPUTS), min(row[p][2] for p in OUTPUTS))}
            for k, row in matrix.items()}


def screen(out, matrix, profiles, create):
    sample = bank(matrix)
    if create:
        tc.screen(out, sample, GUARD, OPTIONS, profiles)
    record = read_json(out / "screen.json")
    require(record["guard_fs"] == GUARD and record["matrix_sha256"] == tc.matrix_hash(sample)
            and record["assumptions_fs"] == {k: list(v) for k, v in OPTIONS.items()}, "Wrong output screen")
    for file, key in (("options.tsv", "options"), ("matrix.tsv", "input"), ("windows.tsv", "output")):
        file_record(out, file, record[key + "_sha256"])
    choice = tc.verify_choices((out / "windows.tsv").read_text(), sample, OPTIONS, GUARD)["outputs"]
    registers = [min(h, s) for rows in matrix.values() for p, (_, h, s) in rows.items() if p.endswith("/D")]
    return dict(choice=choice, depth={"one": 1, "two": 2}.get(choice, 0), register_floor_fs=min(registers),
                screen=digest(out / "screen.json"))


def summarize(host, pads, matrix, checks, profiles):
    groups = {}
    for profile in profiles:
        key = PAIRS[profile]
        folder = host if key == "edge" else pads
        cases, errors = {}, []
        for c in tc.CORNERS:
            old = tc.read_case((folder / "results" / (key + "-" + c + ".log")).read_text())
            name = profile + "-" + c
            cases[name] = matrix[name]
            errors.append(compare(old, matrix[name]))
        worst = min((h, c, p, start) for c, rows in cases.items() for p, (start, h, _) in rows.items()
                    if p in OUTPUTS)
        result = tc.summarize(cases)
        result.update(worst_output=list(worst), max_shift_error_fs=max(errors),
                      electrical=max(lim["violations"] for k in cases for lim in checks[k]["limits"].values()),
                      pulse_ns=min(checks[k]["pulse_ns"] for k in cases))
        print(profile, worst, "max error fs", max(errors), "hold and setup", result["hold_fs"], result["setup_fs"])
        groups[profile] = result
    return groups


def experiment(out, work, review, host, budget, pads, trial, deps):
    prior, _ = tp.experiment(work, review, host, budget, trial, None, None, pads, None)
    profiles = [k for k, v in PAIRS.items() if v == "edge" or v in prior["results"]]
    forecast = tb.query(budget / "classes.tsv", (20000, 250, 0, 4000, 0, 4000))["worst"]
    prediction = dict(projection=digest(pads / "report.json"), worst=[list(x) for x in forecast])
    plan, texts = derive(host, pads, profiles)
    if deps:
        write(out / "prediction.json", prediction)
        ti.stage_inputs(out, host, plan)
    require(read_json(out / "prediction.json") == prediction, "Different design or native prediction")
    for name, text in texts.items():
        path = out / "inputs" / name
        if deps:
            path.write_text(text)
        require(path.read_text() == text, "Changed output timing constraint")
        plan["inputs"]["/work/" + name] = digest(path)
    if deps:
        write(out / "inputs/plan.json", plan)
        tm.execute(out, deps, digest(out / "inputs/plan.json"))
    sha = digest(out / "inputs/plan.json")
    require(tm.validate_files(out, sha) == plan, "Different output stress test")
    request, _ = tm.sta.authority(trial)
    edits = read_json(work / "route/edits.json")["edits"]
    matrix, checks = tm.observations(out, request, edits, profiles)
    groups = summarize(host, pads, matrix, checks, profiles)
    selected = screen(out, matrix, profiles, deps is not None)
    deviations = [abs(groups["zero"][mode + "_fs"] - r[0] / tb.tg.FS)
                  for mode, r in zip(("hold", "setup"), forecast, strict=True)]
    report = dict(schema="pinwheel.output-stress.v1", attempt=work.name, plan=sha, matrix=tc.matrix_hash(matrix),
                  prediction=digest(out / "prediction.json"), results=groups, error_fs=deviations,
                  proposal=selected, inputs=[x.name for x in (review, host, budget, pads)],
                  logs={k: v["log_sha256"] for k, v in checks.items()}, qualified_timing=False)
    if deps:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Different output results")
    require(max(deviations) <= 100 and all(v["max_shift_error_fs"] <= 5 for v in groups.values()),
            "Measured output shifts escaped the model")
    return report


def verify(tag, work, trial):
    folder = tb.directory(tag)
    refs = [tb.directory(k) for k in read_json(folder / "report.json")["inputs"]]
    record = experiment(folder, work, *refs, trial, None)
    proposal = record["proposal"]
    require(record["results"].keys() == PAIRS.keys() and proposal["register_floor_fs"] >= 0
            and proposal["depth"] and all(v["electrical"] == 0 and v["pulse_ns"] > 0
                                          for v in record["results"].values()),
            "Need both drivers, passing registers and a complete output proposal")
    return dict(tag=tag, sha256=digest(folder / "report.json"), depth=proposal["depth"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("attempt", "review", "interface", "budget", "projection", "tag"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--trial", type=Path, required=True)
    parser.add_argument("--deps", type=Path, help="Measure with local tools. Omit to replay.")
    args = parser.parse_args()
    experiment(tc.fresh(args.tag) if args.deps else tb.directory(args.tag), tb.directory(args.attempt),
               tb.directory(args.review), tb.directory(args.interface), tb.directory(args.budget),
               tb.directory(args.projection), args.trial.resolve(strict=True),
               args.deps.resolve(strict=True) if args.deps else None)
