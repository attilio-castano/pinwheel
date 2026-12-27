"""Re-extract a reviewed timing derivative and repeat all 18 timing cases.

Use the same local RCX and STA workers, models, constraints, single-job
lease and coverage readers as the frozen rehearsal. The changing DEF,
netlist and SPEFs live only in a fresh diagnostic directory.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import shutil

import submission_extract as rcx
import submission_shift_hold as shifts
import submission_timing as sta
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_closure as tc
import timing_readback

# 8 unused uio inputs and the original open outputs (no physical load).
UNANNOTATED = "edd4c195c6d88c21873af3fa58cb1a501fe1fcb34f4b67a8df4a579e34c195fe"


def probe():
    base = rcx.current_probe()
    extra = shifts.probe()
    trailer = '    puts "PINWHEEL_ELECTRICAL_COMPLETE'
    # Single-corner process. Export delay arcs for a separate Lean replay.
    sdf = """    if {[info exists ::env(PINWHEEL_SDF)]} {
        write_sdf -digits 9 /results/$::env(PINWHEEL_SDF).sdf
    }
"""
    return (base[:base.index(trailer)] + '    report_parasitic_annotation -report_unannotated\n'
            + sdf + extra[extra.index("    foreach check {max_slew"):])


def stage_plan(root, overrides, timing):
    """Replace only derived views in a new staging tree, before worker admission."""
    plan = read_json(root / "plan.json")
    for name, (source, sha) in overrides.items():
        shutil.copyfile(source, root / name)
        file_record(root, name, sha)
        plan["inputs"]["/work/" + name] = sha
    if timing:
        plan["tasks"] = [t for t in plan["tasks"] if not t["name"].startswith("archive-")]
        require(sorted(t["name"] for t in plan["tasks"]) ==
                sorted(s + "-" + c for s in tc.SCENARIOS for c in tc.CORNERS), "Wrong matrix")
        for task in plan["tasks"]:
            if task["name"].startswith("stock-"):
                task["env"]["PINWHEEL_SDF"] = task["name"]
        (root / "alternate.tcl").write_text(probe())
        plan["inputs"]["/work/alternate.tcl"] = digest(root / "alternate.tcl")
    write(root / "plan.json", plan)
    return digest(root / "plan.json")


def execute(directory, deps, plan):
    sta.execute(directory, (deps / "heavy.lock").resolve(strict=True), image=rcx.STOCK.image)
    file_record(directory / "inputs", "plan.json", plan)


def reference(out, timing, trial, deps):
    """Capture frozen routed delays once. Reject any departure from the frozen endpoint matrix."""
    before = tc.baseline(timing)
    request, _ = sta.authority(trial)
    models = read_json(timing.parent / "readback.json")["models"]
    rcx.stage_timing(out, timing.parent, deps, request, models, trial)
    plan = stage_plan(out / "inputs", {}, True)
    execute(out, deps, plan)
    validate_files(out, plan)
    results = out / "results"
    for key, expected in before.items():
        text = (results / (key + ".log")).read_text()
        annotations(text)
        require(tc.read_case(text) == expected, f"Frozen timing changed at {key}")
    files = {k: digest(results / (k + ".sdf")) for k in before if k.startswith("stock-")}
    write(out / "report.json", dict(schema="pinwheel.timing-reference.v1", plan_sha256=plan,
                                     matrix_sha256=tc.matrix_hash(before), sdf=files, qualified_timing=False))
    print(out, len(files), "frozen SDF cases")


def parasitics(work, timing, trial, deps, change, branches):
    out = work / "extraction"
    out.mkdir()
    rcx.stage(out, trial, deps, "current")
    design = (work / "route/design.def", change["hashes"]["design.def"])
    plan = stage_plan(out / "inputs", {"design.def": design}, False)
    execute(out, deps, plan)
    models = {}
    original = read_json(timing.parent / "readback.json")
    for rc in tc.RC:
        log = out / "results" / (rc + ".log")
        text = log.read_text()
        require(text.count("PINWHEEL_EXTRACTION_COMPLETE " + rc) == 1
                and not re.search(r"^(?:Error[: ]|\[ERROR)", text, re.M), "Incomplete RCX")
        spef = out / "results" / (rc + ".spef")
        before = rcx.inventory((timing / "inputs" / spef.name).read_bytes())
        after = rcx.inventory(spef.read_bytes(), expected=len(before) + len(branches))
        require(after.keys() == before.keys() | {b.encode() for b in branches},
                f"Missing or extra extracted net at {rc}")
        models[rc] = dict(nets=len(after), extracted_sha256=digest(spef), log_sha256=digest(log),
                          normalized_sha256=rcx.spef_data(spef.read_bytes()),
                          reference_sha256=original["models"][rc]["reference_sha256"])
    write(out / "receipt.json", dict(plan_sha256=plan, models=models, route=change,
                                     qualified_extraction=False))
    return models


def run(work, timing, trial, deps):
    tc.baseline(timing)
    route = timing_readback.check(work, timing)
    request, _ = sta.authority(trial)
    edits = read_json(work / "route/edits.json")["edits"]
    models = parasitics(work, timing, trial, deps, route, [r["branch"] for r in edits])
    out = work / "timing"
    rcx.stage_timing(out, work / "extraction", deps, request, models, trial)
    netlist = (work / "route/implemented.v", route["hashes"]["implemented.v"])
    plan = stage_plan(out / "inputs", {"implemented.v": netlist}, True)
    write(out / "inputs.json", dict(plan_sha256=plan, extraction_sha256=digest(work / "extraction/receipt.json")))
    execute(out, deps, plan)


def annotations(text):
    (count, body, partial), = re.findall(
        r"Found (\d+) unannotated drivers\.\n(.*?)Found (\d+) partially unannotated drivers\.", text, re.S)
    require(int(partial) == 0 and int(count) == len(set(body.split())) == 282
            and hashlib.sha256("\n".join(sorted(body.split())).encode()).hexdigest() == UNANNOTATED,
            "Unrecognized parasitic annotation gaps")


def shift_checks(text, corner, delays):
    results = shifts.read_paths(text, corner)
    for key, edge, body in re.findall(r"^PINWHEEL_SHIFT (\w+) (\w+)\n(.*?)(?=^PINWHEEL_)", text, re.M | re.S):
        pin = tc.CRC if key == "crc" else tc.REQUEST
        extra = re.findall(r" ([v^]) (pw_delay_\d+)/X \(sg13cmos5l_(\w+)\)", body)
        expected = [("^" if edge == "rise" else "v", *delays[pin])] if pin in delays else []
        require(extra == expected, "Missing, inverted or unexpected delay on the observed shift")
    return results


def validate_files(out, expected_plan):
    receipt = read_json(out / "execution.json")
    require(receipt["status"] == "completed" and receipt["exit_code"] == 0
            and receipt["container_termination"]["status"] == "absent" and rcx.STOCK.image in receipt["argv"],
            "Unfinished or unexpected native worker")
    file_record(out / "inputs", "plan.json", expected_plan)
    plan = read_json(out / "inputs/plan.json")
    for name, sha in plan["inputs"].items():
        if Path(name).parent == Path("/work"):
            file_record(out / "inputs", Path(name).name, sha)
    return plan


def measured(work, timing, trial):
    route = timing_readback.check(work, timing)
    request, _ = sta.authority(trial)
    out = work / "timing"
    info = read_json(out / "inputs.json")
    file_record(work / "extraction", "receipt.json", info["extraction_sha256"])
    extraction = read_json(work / "extraction/receipt.json")
    require(route == extraction["route"], "Route changed after measurement")
    extract_plan = validate_files(work / "extraction", extraction["plan_sha256"])
    plan = validate_files(out, info["plan_sha256"])
    require(extract_plan["inputs"]["/work/design.def"] == route["hashes"]["design.def"]
            and plan["inputs"]["/work/implemented.v"] == route["hashes"]["implemented.v"]
            and (out / "inputs/alternate.tcl").read_text() == probe(), "Derived inputs changed")
    for model, data in extraction["models"].items():
        file_record(work / "extraction/results", model + ".spef", data["extracted_sha256"])
        file_record(out / "inputs", model + ".spef", data["extracted_sha256"])
    edits = read_json(work / "route/edits.json")["edits"]
    delays = {r["pin"]: (r["instance"], r["kind"]) for r in edits}
    matrix, checks = {}, {}
    for row in request["cases"]:
        for scenario in tc.SCENARIOS:
            key = scenario + "-" + sta.identity(row)
            log = out / "results" / (key + ".log")
            text = log.read_text()
            annotations(text)
            data = sta.measure(log, row, request["endpoint_expectations"])
            data["shifts"] = shift_checks(text, row["corner"], delays)
            data["limits"] = shifts.read_limits(text)
            matrix[key] = tc.read_case(text)
            checks[key] = data
    return matrix, checks, route


def changes(before, after, choices, guard):
    """Check actual net effects across cases. Retain surprises even on passing trials."""
    require(before.keys() == after.keys() and all(before[k].keys() == after[k].keys() for k in before),
            "Different case or endpoint coverage")
    pins = sorted(next(iter(before.values())))
    failed_before, failed_after, missed_guard, off_model = [], [], [], []
    deltas = {}
    for p in pins:
        need, _ = tc.margins(before, p, 0)
        post, room = tc.margins(after, p, 0)
        if need > 0:
            failed_before.append(p)
        if post > 0:
            failed_after.append(p)
        if p not in choices:
            continue
        early = min(after[k][p][1] - before[k][p][1] for k in before)
        late = max(before[k][p][2] - after[k][p][2] for k in before)
        lo, hi = tc.OPTIONS[choices[p]]
        deltas[p] = dict(cell=choices[p], hold_before_fs=-need, hold_after_fs=-post, setup_after_fs=room,
                         hold_gain_min_fs=early, setup_cost_max_fs=late)
        if early < lo or late > hi:
            off_model.append(p)
        if min(-post, room) < guard:
            missed_guard.append(p)
    return dict(edited=deltas, outside_assumptions=off_model, edited_missing_guard=missed_guard,
                newly_negative=sorted(set(failed_after) - set(failed_before)),
                repaired=sorted(set(failed_before) - set(failed_after)))


def review(work, timing, trial, out):
    before = tc.baseline(timing)
    matrix, checks, route = measured(work, timing, trial)
    request = read_json(work / "request.json")
    guard = request["guard_fs"]
    deltas = changes(before, matrix, request["choices"], guard)
    _, result = tc.screen(out, matrix, guard)
    write(out / "effects.json", deltas)
    write(out / "checks.json", checks)
    limits = Counter({kind: max(r["limits"][kind]["violations"] for r in checks.values())
                      for kind in shifts.LIMITS})
    summary = dict(schema="pinwheel.timing-derivative.v1", attempt=work.name, matrix_sha256=tc.matrix_hash(matrix),
                   route=route, guard_fs=guard, edited=len(deltas["edited"]),
                   missed_guard=len(deltas["edited_missing_guard"]), surprised=len(deltas["outside_assumptions"]),
                   newly_negative=len(deltas["newly_negative"]), repaired=len(deltas["repaired"]),
                   scenarios=result["scenarios"], worst_limit_counts=dict(limits),
                   evidence={name: digest(out / name) for name in ("effects.json", "checks.json", "screen.json")},
                   qualified_timing=False, tapeout_ready=False)
    write(out / "report.json", summary)
    print(out, {k: v for k, v in summary.items() if k not in ("route", "evidence")})
    print("Route", route["markers"], "antenna", route["antenna"], "clock routes changed", len(route["clocks"]))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("run", "review", "reference"))
    for flag in ("trial", "timing"):
        parser.add_argument("--" + flag, type=Path, required=True)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--deps", type=Path)
    parser.add_argument("--tag")
    args = parser.parse_args()
    if args.mode == "reference":
        return reference(tc.fresh(args.attempt), args.timing.resolve(), args.trial.resolve(),
                         args.deps.resolve(strict=True))
    work = tc.BASE / args.attempt
    require(work.resolve() == work and work.parent == tc.BASE, "Invalid route directory")
    if args.mode == "run":
        run(work, args.timing.resolve(), args.trial.resolve(), args.deps.resolve(strict=True))
    else:
        review(work, args.timing.resolve(), args.trial.resolve(), tc.fresh(args.tag))


if __name__ == "__main__":
    main()
