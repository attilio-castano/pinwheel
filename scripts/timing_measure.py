"""Re-extract a reviewed timing derivative and repeat all 18 timing cases.

Use the same local RCX and STA workers, models, constraints, single-job
lease and coverage readers as the frozen rehearsal. The changing DEF,
netlist and SPEFs live only in a fresh diagnostic directory.
"""
import argparse
from collections import Counter
import hashlib
import json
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

# Hypothesis for one additional D3 placed before other private D repairs.
# Keep the frozen and first local catalogues unchanged.
LONG_LEAF = {"dlygate4sd3_1": (190000, 950000)}

# The last three buffer prices need progressively closer D sites.
# All are net hypotheses that the next route must measure separately.
SHIELD = {"keep": (0, 0), "buf_1": (27000, 1300000), "buf_near": (27000, 800000),
          "buf_close": (27000, 500000), "buf_local": (27000, 300000), "dlygate4sd1_1": (80000, 1500000)}

# Only try the two extra prices on the measured _2028_ register bank.
# Offer the more conservative hypothesis first at each site radius.
BUS = {"keep": SHIELD["keep"], "buf_1": SHIELD["buf_1"], "buf_near": SHIELD["buf_near"],
       "buf_bus30": (27000, 700000), "buf_close": SHIELD["buf_close"], "buf_local": SHIELD["buf_local"],
       "buf_bus8": (27000, 240000), "dlygate4sd1_1": SHIELD["dlygate4sd1_1"]}

# Test a second buffer only on a measured, singly buffered NOR-bank branch.
TANDEM = {**BUS, "buf_tandem": (27000, 180000)}

# 8 unused uio inputs and the original open outputs (no physical load).
UNANNOTATED = "edd4c195c6d88c21873af3fa58cb1a501fe1fcb34f4b67a8df4a579e34c195fe"
# Unchanged PDK, tool binaries, constraints, scripts and complete task lists.
# Only the separately checked derived views and diagnostic probe are omitted.
RCX_PLAN = "eca6bae483258d941235ea91e9778d85add6165cd8248c59ec2f1cf7644186df"
STA_PLAN = "9471b2a0621ce3084ada06683fd56621c70f3cffa67a8b25f940a9f43569adcc"


def check_plan(plan, timing):
    fixed = dict(plan, inputs=plan["inputs"].copy())
    names = ["implemented.v", "alternate.tcl", *(r + ".spef" for r in tc.RC)] if timing else ["design.def"]
    for name in names:
        del fixed["inputs"]["/work/" + name]
    require(hashlib.sha256(json.dumps(fixed, sort_keys=True).encode()).hexdigest() ==
            (STA_PLAN if timing else RCX_PLAN), "Review changed tools, scenarios, constraints or PDK")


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
    check_plan(plan, timing)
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


def reset_loads(inventory, moves):
    # The largest RESET_B capacitance_range endpoint in the three pinned
    # Liberties is 0.00642922 pF. Round up and include every receiver.
    counts = Counter(row["net"] for row in moves)
    totals = {name: inventory[name.encode()] + (n + 1) * 0.00643 for name, n in counts.items()}
    require(all(n < 8 for n in counts.values()), "Excess reset fanout")
    return dict(shared=len(counts), worst_pf=max(totals.values(), default=0.0),
                above_default_pf=sorted(k for k, total in totals.items() if total > 0.3))


def parasitics(work, timing, trial, deps, change, edits):
    branches = {r["branch"].encode() for r in timing_readback.additions(edits)}
    moves = edits.get("moves", [])
    removed = {m["removed"].encode() for m in moves}
    out = work / "extraction"
    out.mkdir()
    rcx.stage(out, trial, deps, "current")
    design = (work / "route/design.def", change["hashes"]["design.def"])
    require(b"Via1_DC2L" not in design[0].read_bytes(), "Review changed Metal1 via enclosure")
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
        after = rcx.inventory(spef.read_bytes(), expected=len(before) + len(branches) - len(removed))
        require(after.keys() == (before.keys() - removed) | branches,
                f"Missing or extra extracted net at {rc}")
        models[rc] = dict(nets=len(after), extracted_sha256=digest(spef), log_sha256=digest(log),
                          resets=reset_loads(after, moves),
                          normalized_sha256=rcx.spef_data(spef.read_bytes()),
                          reference_sha256=original["models"][rc]["reference_sha256"])
    write(out / "receipt.json", dict(plan_sha256=plan, models=models, route=change,
                                     qualified_extraction=False))
    return models


def run(work, timing, trial, deps):
    tc.baseline(timing)
    route = timing_readback.check(work, timing)
    request, _ = sta.authority(trial)
    edits = read_json(work / "route/edits.json")
    models = parasitics(work, timing, trial, deps, route, edits)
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


def stages(work):
    """Use the full chain in electrical order, including every later split."""
    edits = read_json(work / "route/edits.json")
    return [*edits["edits"], *timing_readback.secondary(edits)]


def path_delays(edits):
    result = {}
    for row in edits:
        pin = row["pin"]
        if pin in (tc.CRC, tc.REQUEST):
            result.setdefault(pin, []).append((row["instance"], row["kind"]))
    return result


def shift_checks(text, corner, delays):
    results = shifts.read_paths(text, corner)
    for key, edge, body in re.findall(r"^PINWHEEL_SHIFT (\w+) (\w+)\n(.*?)(?=^PINWHEEL_)", text, re.M | re.S):
        pin = tc.CRC if key == "crc" else tc.REQUEST
        extra = re.findall(r" ([v^]) (pw_delay_\d+)/X \(sg13cmos5l_(\w+)\)", body)
        expected = [("^" if edge == "rise" else "v", *stage) for stage in delays.get(pin, [])]
        require(extra == expected, "Missing, inverted or unexpected delay on the observed shift")
    return results


def validate_files(out, expected_plan):
    receipt = read_json(out / "execution.json")
    require(receipt["status"] == "completed" and receipt["exit_code"] == 0
            and receipt["container_termination"]["status"] == "absent" and rcx.STOCK.image in receipt["argv"],
            "Unfinished or unexpected native worker")
    return validate_inputs(out, expected_plan)


def validate_inputs(out, expected_plan):
    """Check the plan and its local inputs, without claiming a worker ran."""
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
    check_plan(extract_plan, False)
    check_plan(plan, True)
    require(extract_plan["inputs"]["/work/design.def"] == route["hashes"]["design.def"]
            and plan["inputs"]["/work/implemented.v"] == route["hashes"]["implemented.v"]
            and (out / "inputs/alternate.tcl").read_text() == probe(), "Derived inputs changed")
    require(set(extraction["models"]) == set(tc.RC), "Incomplete parasitic matrix")
    for model, data in extraction["models"].items():
        file_record(work / "extraction/results", model + ".log", data["log_sha256"])
        file_record(work / "extraction/results", model + ".spef", data["extracted_sha256"])
        file_record(out / "inputs", model + ".spef", data["extracted_sha256"])
    matrix, checks = observations(out, request, stages(work))
    return matrix, checks, route


def observations(out, request, edits, scenarios=tc.SCENARIOS):
    """The same endpoint, path, pulse, annotation and electrical checks on every RC experiment."""
    delays = path_delays(edits)
    matrix, checks = {}, {}
    for row in request["cases"]:
        for scenario in scenarios:
            key = scenario + "-" + sta.identity(row)
            log = out / "results" / (key + ".log")
            text = log.read_text()
            annotations(text)
            data = sta.measure(log, row, request["endpoint_expectations"])
            data["shifts"] = shift_checks(text, row["corner"], delays)
            data["limits"] = shifts.read_limits(text)
            if scenario == "stock":
                data["sdf_sha256"] = digest(log.with_suffix(".sdf"))
            matrix[key] = tc.read_case(text)
            checks[key] = data
    return matrix, checks


def changes(before, after, choices, guard, options=tc.OPTIONS):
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
        lo, hi = options[choices[p]]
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
    guard = request.get("reserve_fs", request["guard_fs"])
    options = tc.CATALOGUES[request.get("catalogue", "pilot")]
    choices = request["choices"].copy()
    for pin in request.get("close", []):
        require(choices[pin] == "buf_1" and "buf_close" in options, "Unexpected priority site")
        choices[pin] = "buf_close"
    # Price each new stage relative to the chip where its window was
    # chosen. A second stage is not covered by a one-stage estimate.
    pads = set(request.get("pads", []))
    leaves = request.get("leaves", {})
    mixed = request.get("mixed_cells", {})
    later = pads | leaves.keys() | mixed.keys()
    deltas = changes(before, matrix, {k: v for k, v in choices.items() if k not in later}, guard, options)
    for field, change, stage_cells, catalogue in (
            ("pads", "reserve", dict.fromkeys(pads - leaves.keys() - mixed.keys(), "buf_1"), options),
            ("leaves", "extend", {k: v for k, v in leaves.items() if k not in mixed}, options | LONG_LEAF),
            ("mixed_cells", "mix_screen", mixed, TANDEM)):
        if not request.get(field):
            continue
        original = work
        seen = set()
        while True:
            node = read_json(original / "request.json")
            require(original.name not in seen and node.get(field) == request[field], f"Missing {field} source")
            seen.add(original.name)
            original = tc.BASE / node["parent"]
            require(original.resolve() == original and original.parent == tc.BASE, "Wrong repair parent")
            file_record(original, "request.json", node["parent_request_sha256"])
            if node.get(change):
                break
        parent, _, _ = measured(original, timing, trial)
        # Price only the latest repair on a given D pin against its own parent.
        stage = changes(parent, matrix, stage_cells, guard, catalogue)
        if field == "pads":
            deltas.update(reserve_parent=original.name, reserve_pins=sorted(pads))
        elif field == "leaves":
            require(node["extend"]["leaves"] == leaves, "Changed D choices")
            deltas.update(input_parent=original.name, input_leaves=sorted(leaves))
        else:
            require(node["mix_screen"]["cells"] == mixed, "Changed mixed repair")
            deltas.update(mixed_parent=original.name, mixed_pins=sorted(mixed))
        require(not deltas["edited"].keys() & stage["edited"].keys(), "Counted one D pin twice")
        deltas["edited"].update(stage["edited"])
        for key in ("outside_assumptions", "edited_missing_guard"):
            deltas[key] = sorted(deltas[key] + stage[key])
    _, result = tc.screen(out, matrix, guard, options)
    write(out / "effects.json", deltas)
    write(out / "checks.json", checks)
    limits = Counter({kind: max(r["limits"][kind]["violations"] for r in checks.values())
                      for kind in shifts.LIMITS})
    models = read_json(work / "extraction/receipt.json")["models"]
    resets = {k: m["resets"] for k, m in models.items() if "resets" in m}
    if route.get("reset_moves"):
        require(len(resets) == len(models), "Missing reset checks")
    summary = dict(schema="pinwheel.timing-derivative.v1", attempt=work.name, matrix_sha256=tc.matrix_hash(matrix),
                   route=route, guard_fs=guard, edited=len(deltas["edited"]),
                   missed_guard=len(deltas["edited_missing_guard"]), surprised=len(deltas["outside_assumptions"]),
                   newly_negative=len(deltas["newly_negative"]), repaired=len(deltas["repaired"]),
                   scenarios=result["scenarios"], worst_limit_counts=dict(limits), reset_loads=resets,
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
