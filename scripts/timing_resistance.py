"""Cross-check a routed timing derivative using the retained ITF resistance experiment.

Keep the December LEF geometry, draft capacitance tables, named VIARES
and STA cases unchanged. Use the resistance fields of the retained
per-corner LEFs, checking the MAX case for identity. Sensitivity only.
"""
import argparse
import json
from collections import Counter
from decimal import Decimal
from pathlib import Path
import re
import shutil

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_extract as rcx
import timing_closure as tc
import timing_interface as ti
import timing_measure as tm

TECH = "sg13cmos5l_tech.lef"
ITF = {
    "MIN": "968a1a819d81b4e342690de41663ab0f29886c01d50d62339375892b7db7a1c9",
    "TYP": "51c517183ba619d10f5b49b50ebbb8c9ff035370407d76c23486956213f25fc3",
    "MAX": "3edd5a1ad31e8307be537d0d1b85c3258fefeb21aac04aaa476e4f72de4cffd5",
}


def overlay(current, legacy_max, legacy):
    """Change only active resistance lines, checking even their whitespace and positions."""
    lines, original, selected = [s.splitlines(keepends=True) for s in (current, legacy_max, legacy)]
    require(len(lines) == len(original) == len(selected), "Unexpected LEF structure")
    for i, (before, change) in enumerate(zip(original, selected, strict=True)):
        if before == change:
            continue
        require(before == lines[i] and all(re.fullmatch(r"  RESISTANCE (?:RPERSQ )?[0-9.]+ ;\n", x)
                                           for x in (before, change)), "Unexpected LEF difference")
        lines[i] = change
    return "".join(lines)


def variants(inputs, trial):
    old = trial / "itf-resistance-01"
    for name, sha in ITF.items():
        file_record(old, name + "/tech.lef", sha)
    current = (inputs / TECH).read_text()
    for name in tc.RC:
        variant = overlay(current, (old / "MAX/tech.lef").read_text(), (old / name / "tech.lef").read_text())
        require((variant == current) == (name == "MAX"), "MAX alone must match unchanged LEF")
        yield name + ".lef", variant
    require(rcx.RCX.count("read_lef -tech " + TECH) == 1, "Review extraction probe")
    yield "extract.tcl", rcx.RCX.replace("read_lef -tech " + TECH, 'read_lef -tech "$::env(MODEL).lef"')


def stage(work, out, deps, trial, route):
    out.mkdir()
    rcx.stage(out, trial, deps, "current")
    inputs = out / "inputs"
    shutil.copyfile(work / "route/design.def", inputs / "design.def")
    file_record(inputs, "design.def", route["hashes"]["design.def"])
    plan = read_json(inputs / "plan.json")
    tm.check_plan(plan, False)
    plan["inputs"]["/work/design.def"] = route["hashes"]["design.def"]
    for name, data in variants(inputs, trial):
        (inputs / name).write_text(data)
        plan["inputs"]["/work/" + name] = digest(inputs / name)
    write(inputs / "plan.json", plan)
    return digest(inputs / "plan.json")


def verify(work, out, trial, sha):
    expected = read_json(work / "extraction/inputs/plan.json")
    tm.check_plan(expected, False)
    for name, data in variants(work / "extraction/inputs", trial):
        path = out / "inputs" / name
        require(path.read_text() == data, "Unexpected ITF or extraction changes")
        expected["inputs"]["/work/" + name] = digest(path)
    require(tm.validate_files(out, sha) == expected, "Different resistance extraction plan")


def compare_networks(original, updated, n):
    """Check unchanged terminal maps and bound any change in printed totals.

    The 50 ohm RC merge threshold can move capacitance between internal
    nodes when the resistance varies. Retain the full changed network for
    STA. Reject total-cap changes over one unit at six significant digits.
    """
    rows = rb"^\*D_NET (\*\d+) ([\d.eE+-]+)\n\*CONN\n((?:\*[IP] [^\n]+\n)+)"
    require(rcx.names(original) == rcx.names(updated), "Name map changed")
    old, new = [rcx.inventory(data, n) for data in (original, updated)]
    require(old.keys() == new.keys(), "Wire inventory changed")
    count = changes = 0
    largest = Decimal(0)
    for before, after in zip(re.finditer(rows, original, re.M), re.finditer(rows, updated, re.M), strict=True):
        count += 1
        require(before[1] == after[1] and before[3] == after[3], "Terminal inventory changed")
        if before[2] != after[2]:
            a, b = Decimal(before[2].decode()), Decimal(after[2].decode())
            require(a > 0 and b > 0 and abs(a - b) <= Decimal(1).scaleb(min(a.adjusted(), b.adjusted()) - 5),
                    "Substantial change in printed total capacitance")
            largest = max(largest, abs(a - b))
            changes += int(a != b)
    require(count == n, "Incomplete terminal comparison")
    return dict(changed_totals=changes, largest_change_pf=float(largest))


def model_record(work, extraction, k, ref):
    log = extraction / "results" / (k + ".log")
    text = log.read_text()
    require(text.count("PINWHEEL_EXTRACTION_COMPLETE " + k) == 1
            and not re.search(r"^(?:Error[: ]|\[ERROR)", text, re.M), "Alternate extraction incomplete")
    spef = extraction / "results" / (k + ".spef")
    original = work / "extraction/results" / spef.name
    file_record(original.parent, spef.name, ref["extracted_sha256"])
    data = spef.read_bytes()
    comparison = compare_networks(original.read_bytes(), data, ref["nets"])
    normalized = rcx.spef_data(data)
    require((normalized == ref["normalized_sha256"]) == (k == "MAX"), "Missing resistance change or drift in MAX")
    return dict(extracted_sha256=digest(spef), reference_sha256=ref["reference_sha256"],
                log_sha256=digest(log), normalized_sha256=normalized, nets=ref["nets"], **comparison)


def reopen(work, folder, matrix, trial, route_state, original_early):
    record = read_json(folder / "report.json")
    require(record["schema"] == "pinwheel.timing-resistance.v2" and record["attempt"] == work.name
            and record["before"] == tc.matrix_hash(matrix), "Different resistance baseline")
    file_record(folder / "extraction", "receipt.json", record["extraction"])
    file_record(folder, "checks.json", record["checks"])
    receipt = read_json(folder / "extraction/receipt.json")
    require(receipt["route"] == route_state, "Different resistance experiment route")
    require(record["itf"] == ITF, "Unexpected resistance source")
    verify(work, folder / "extraction", trial, receipt["plan_sha256"])
    plan = tm.validate_files(folder / "timing", record["plan"])
    tm.check_plan(plan, True)
    require(plan["inputs"]["/work/implemented.v"] == route_state["hashes"]["implemented.v"] and
            (folder / "timing/inputs/alternate.tcl").read_text() == tm.probe(), "Different resistance netlist or probe")
    reference = read_json(work / "extraction/receipt.json")["models"]
    for k in tc.RC:
        require(model_record(work, folder / "extraction", k, reference[k]) == receipt["models"][k],
                "Resistance comparison changed")
        for sub in ("extraction/results", "timing/inputs"):
            file_record(folder / sub, k + ".spef", receipt["models"][k]["extracted_sha256"])
    request, _ = tm.sta.authority(trial)
    edits = read_json(work / "route/edits.json")["edits"]
    after, checks = tm.observations(folder / "timing", request, edits)
    early, extra, _, profiles, sha = ti.experiment(folder / "interface", folder / "timing", after, trial, edits)
    require(sha == record["interface"] and record["earlier"] == tc.matrix_hash(early)
            and profiles == record["profiles"]
            and all(early[k] == original_early[k] for k in early if "-MAX-" in k), "Wrong early resistance control")
    require(record["after"] == tc.matrix_hash(after) and all(after[k] == matrix[k] for k in matrix if "-MAX-" in k)
            and json.loads(json.dumps(checks | extra)) == read_json(folder / "checks.json"),
            "Invalid resistance comparison")
    return after | early, checks | extra


def evaluate(work, out, deps, timing, trial):
    before, _, route = tm.measured(work, timing, trial)
    require(route["markers"] == 0, "Route unfinished")
    request, _ = tm.sta.authority(trial)
    extraction = out / "extraction"
    plan = stage(work, extraction, deps, trial, route)
    tm.execute(extraction, deps, plan)
    verify(work, extraction, trial, plan)
    reference = read_json(work / "extraction/receipt.json")["models"]
    models = {k: model_record(work, extraction, k, ref) for k, ref in reference.items()}
    write(extraction / "receipt.json", dict(plan_sha256=plan, models=models, route=route,
                                            qualified_extraction=False))
    path = out / "timing"
    rcx.stage_timing(path, extraction, deps, request, models, trial)
    key = "implemented.v"
    plan = tm.stage_plan(path / "inputs", {key: (work / "route" / key, route["hashes"][key])}, True)
    tm.execute(path, deps, plan)
    tm.check_plan(tm.validate_files(path, plan), True)
    edits = read_json(work / "route/edits.json")["edits"]
    after, checks = tm.observations(path, request, edits)
    require(after.keys() == before.keys() and all(after[k] == before[k] for k in before if "-MAX-" in k),
            "Identical control failed")
    print("Alternate extraction replay complete. Checking both earlier input times.", flush=True)
    (out / "interface").mkdir()
    early, extra, _, profiles, interface_plan = ti.experiment(out / "interface", path, after, trial, edits, deps)
    checks.update(extra)
    write(out / "checks.json", checks)
    shifts = {}
    for key in sorted(before):
        def deltas(i):
            return [after[key][p][i] - before[key][p][i] for p in before[key]]
        moves = [deltas(i) for i in (1, 2)]
        shifts[key] = {mode: [min(row), max(row)] for mode, row in zip(("hold", "setup"), moves, strict=True)}
    limits = Counter({k: max(v["limits"][k]["violations"] for v in checks.values()) for k in tm.shifts.LIMITS})
    _, result = tc.screen(out, after, 0)
    write(out / "report.json", dict(schema="pinwheel.timing-resistance.v2", attempt=work.name, itf=ITF,
                                    interface=interface_plan, earlier=tc.matrix_hash(early), profiles=profiles,
                                    plan=plan, extraction=digest(extraction / "receipt.json"),
                                    before=tc.matrix_hash(before), after=tc.matrix_hash(after), shifts_fs=shifts,
                                    scenarios=result["scenarios"], worst_limit_counts=dict(limits),
                                    checks=digest(out / "checks.json"), qualified_timing=False))
    print(out, result["scenarios"], dict(limits))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("deps", "timing", "trial"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--tag", required=True)
    args = parser.parse_args()
    work = tc.BASE / args.attempt
    require(work.resolve() == work and work.parent == tc.BASE, "Unexpected route directory")
    evaluate(work, tc.fresh(args.tag), args.deps.resolve(strict=True), args.timing.resolve(strict=True),
             args.trial.resolve(strict=True))
