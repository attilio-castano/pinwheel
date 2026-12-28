"""Reopen measurements and join local evidence for one engineering derivative.

This report is never an entry or a fabrication approval. Missing optional
jobs are explicitly incomplete. Use --require-all for a local regression gate.
"""
import argparse
from collections import Counter
import json
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_equivalence as eq
import submission_precheck as precheck
import timing_budget as budget
import timing_closure as tc
import timing_detour as detour
import timing_graph as graph
import timing_interface as interface
import timing_measure as tm
import timing_proof as proof
import timing_resistance as itf
import timing_route as route
import timing_views as tv


def directory(tag):
    folder = tc.BASE / tag
    require(folder.parent == tc.BASE and folder.resolve() == folder and folder.is_dir(), "Unexpected evidence tag")
    return folder


def lineage(work, matrix, trial=None):
    """Reopen every Lean decision including any later input edit."""
    chain, request = [], read_json(work / "request.json")
    target = request.get("reserve_fs", request["guard_fs"])
    while "parent" in request:
        insert = request.get("insert_inputs")
        protect = request.get("protection")
        reserve = request.get("reserve")
        extend = request.get("extend")
        outputs = request.get("output_screen")
        resize = request.get("resize_screen")
        shield = request.get("mix_screen")
        changes = sum(map(bool, (insert, protect, reserve, extend, outputs, resize, shield)))
        require(work.name not in chain and (request["reroute"] or changes)
                and not request["inspect"] and changes <= 1,
                "Bad route lineage")
        chain.append(work.name)
        parent = directory(request["parent"])
        file_record(parent, "request.json", request["parent_request_sha256"])
        file_record(parent / "route", "design.odb", request["parent_odb_sha256"])
        file_record(parent / "route", "edits.json", request["parent_edits_sha256"])
        old = read_json(parent / "request.json")
        if not protect:
            require(request.get("protected") == old.get("protected"), "Changed protection plan")
        if not extend:
            require(request.get("extension") == old.get("extension") and request.get("leaves") == old.get("leaves"),
                    "Changed extra input stages or local delays")
        if not shield:
            require(request.get("mixed_cells") == old.get("mixed_cells")
                    and request.get("bank_sites") == old.get("bank_sites"), "Changed mixed repair plan")
        if not resize:
            require(request.get("sized_cells") == old.get("sized_cells"), "Changed buffer size plan")
        if not outputs:
            require(request.get("output_depth") == old.get("output_depth"), "Changed output depth")
        if not reserve:
            require(request.get("pads") == old.get("pads") and request.get("reserve_fs") == old.get("reserve_fs"),
                    "Changed reserve plan")
        if insert:
            require(trial and not old.get("chains") and request["chains"] == insert["chains"]
                    and request["choices"] == old["choices"] | insert["extra"]
                    and detour.input_evidence(parent, directory(insert["review"]), directory(insert["report"]),
                                              trial, bool(insert["extra"])) == insert, "Wrong input screen")
            detour.check_insertion(parent, work, insert)
        else:
            require(request.get("chains") == old.get("chains") and request["choices"] == old["choices"],
                    "Wire pass changed cell choices")
            if protect:
                detour.check_protection(parent, work, request)
            elif reserve:
                require(trial and detour.timing_reserve.verify(reserve["tag"], parent, trial) == reserve,
                        "Wrong reserve screen")
                detour.check_reserve(parent, work, request)
            elif extend:
                require(trial and detour.timing_ingress.verify(extend["tag"], parent, trial) == extend,
                        "Wrong input extension screen")
                detour.check_extension(parent, work, request)
            elif outputs:
                require(trial and detour.timing_output.verify(outputs["tag"], parent, trial) == outputs,
                        "Wrong output screen")
                detour.check_outputs(parent, work, request)
            elif resize:
                require(not request["reroute"] and request.get("output_depth") == 2
                        and not request["parent_antenna"]
                        and detour.timing_cut.verify(resize["tag"], parent) == resize, "Wrong cut screen")
                detour.check_resize(parent, work, request)
            elif shield:
                require(not request["reroute"] and not request["parent_antenna"] and old.get("sized_cells")
                        and detour.timing_shield.verify(shield["tag"], parent, trial) == shield, "Wrong mixed screen")
                detour.check_shield(parent, work, request)
            else:
                file_record(work / "route", "edits.json", request["parent_edits_sha256"])
                file_record(work / "route", "implemented.v", digest(parent / "route/implemented.v"))
        for k in ("guard_fs", "scope", "share", "slide", "close", "catalogue", "matrix_sha256",
                  "screen_sha256", "odb_sha256", "lib_sha256"):
            require(old.get(k) == request.get(k), f"Wire pass changed {k}")
        work, request = parent, old
    require(not any(request.get(k) for k in ("chains", "protected", "pads", "reserve_fs", "extension", "leaves",
                                               "output_depth", "sized_cells", "mixed_cells")),
            "Unexpected initial edits")
    file_record(work, "screen.json", request["screen_sha256"])
    screen = read_json(work / "screen.json")
    for name, key in (("windows.tsv", "output"), ("options.tsv", "options"), ("matrix.tsv", "input")):
        file_record(work, name, screen[key + "_sha256"])
    options = tc.CATALOGUES[request.get("catalogue", "pilot")]
    guard = request["guard_fs"]
    cells = tc.verify_choices((work / "windows.tsv").read_text(), matrix, options, guard)
    require(screen["schema"] == "pinwheel.timing-screen.v1" and screen["qualified_timing"] is False
            and screen["counts"] == dict(Counter(cells.values())) and guard >= 0
            and screen["guard_fs"] == guard and screen["matrix_sha256"] == request["matrix_sha256"] == tc.FROZEN_MATRIX
            and screen["assumptions_fs"] == {k: list(v) for k, v in options.items()}
            and request.get("close", []) == sorted(k for k, v in cells.items() if v == "buf_close")
            and route.select(matrix, cells, request["scope"]) == request["choices"], "Different placement decision")
    return [work.name, *reversed(chain)], target


def stats(matrix, checks):
    """Report slack minima regardless of which case controls each endpoint."""
    require(matrix and matrix.keys() == checks.keys(), "Missing case or check")
    pins = next(iter(matrix.values())).keys()
    require(pins and all(rows.keys() == pins for rows in matrix.values()), "Different endpoint inventory")
    for r in checks.values():
        require(set(r["limits"]) == set(tm.shifts.LIMITS)
                and all(type(v["violations"]) is int and v["violations"] >= 0 for v in r["limits"].values()),
                "Invalid electrical checks")
    slacks = {}
    for pin in pins:
        need, room = tc.margins(matrix, pin, 0)
        slacks[pin] = -need, room
    limits = {k: max(r["limits"][k]["violations"] for r in checks.values()) for k in tm.shifts.LIMITS}
    pulse = min(r["pulse_ns"] for r in checks.values())
    hold, setup = [min((x[i], p) for p, x in slacks.items()) for i in (0, 1)]
    return dict(hold_fs=hold[0], hold_pin=hold[1], setup_fs=setup[0], setup_pin=setup[1],
                negative_hold=sum(h < 0 for h, _ in slacks.values()), negative_setup=sum(s < 0 for _, s in slacks.values()),
                pulse_ns=pulse, electrical=limits, passed=min(hold[0], setup[0], pulse) >= 0 and not any(limits.values()))


def logic(work, folder, hashes, timing):
    data = read_json(folder / "report.json")
    require(data["schema"] == "pinwheel.derivative-equivalence.v1" and data["attempt"] == work.name
            and data["states"] == eq.BITS and data["outputs"] == 24 and data["equivalent"] is True
            and data["rejected"] == list(eq.CONTROLS) and data["initialization_checked"] is True
            and data["reset_mutants_rejected"] == 2 and data["rtl"] == eq.RTL and data["liberty"] == eq.LIB_SHA
            and data["netlist"] == hashes["implemented.v"] == data["replay"]["netlist"], "Logic mismatch")
    for name, sha in eq.RTL.items():
        file_record(tc.ROOT / "src", name, sha)
    for name, sha in data["artifacts"].items():
        file_record(folder, name, sha)
    file_record(timing.parents[1] / "shift", "activity.txt", data["replay"]["activity"])
    require(data["replay"]["public_trace"] == "a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c",
            "Changed public behavior")
    return dict(passed=True, registers=data["states"], outputs=data["outputs"], trace=data["replay"]["public_trace"])


def native(work, review, folder, matrix, transitions):
    record = read_json(folder / "report.json")
    sidecar = read_json(transitions / "report.json")
    require(record["measurement"] == digest(review / "report.json") and record["matrix_sha256"] == tc.matrix_hash(matrix)
            and record["schema"] == "pinwheel.timing-graph.v1" and record["qualified_timing"] is False,
            "Wrong timing replay")
    require(sidecar["schema"] == graph.TRANSITION_SCHEMA and sidecar["matrix_sha256"] == record["matrix_sha256"],
            "Different transition export")
    _, sdf = graph.inputs(work / "timing", review)
    require(record["cases"].keys() == sdf.keys() == sidecar["cases"].keys(), "Incomplete native case inventory")
    graph.validate_transitions(transitions, sidecar["plan"], work / "timing", sdf)
    solver = tc.ROOT / ".lake/build/bin/timing_graph"
    require(digest(solver) == record["solver"], "Use the same native solver or replay the graphs again")
    values = []
    for key, entry in record["cases"].items():
        case = folder / key
        extra = sidecar["cases"][key]
        require(entry["sdf"] == sdf[key] == extra["sdf"] and entry["transitions"] == extra["edges"],
                "Missing exact transition binding")
        for suffix in ("edges", "log"):
            file_record(transitions / "results", key + "." + suffix, extra[suffix])
        require(tc.read_case((transitions / "results" / (key + ".log")).read_text()) == matrix[key],
                "Different transition timing")
        for name in ("graph", "replay", "exhaustive"):
            file_record(case, name + ".tsv", entry[name])
        # Reconstruct the complete graph without trusting or rewriting its saved bytes.
        lib = work / "timing/inputs" / ("sg13cmos5l_stdcell_" + key.split("nom_")[1] + ".lib")
        file_record(lib.parent, lib.name, entry["liberty"])
        rebuilt = graph.compile_case(work / "timing/results" / (key + ".sdf"), lib, matrix[key],
                                     case / "graph.tsv", transitions / "results" / (key + ".edges"), verify=True)
        require(all(entry[k] == v for k, v in rebuilt.items()), "Stale graph inventory")
        result = (case / "replay.tsv").read_text()
        current, _, _ = graph.evaluate(solver, case / "graph.tsv")
        require(current == result, "Checked replay changed")
        graph.same_extrema(result, (case / "exhaustive.tsv").read_text())
        data, _ = graph.compare(result, matrix[key])
        require(all(entry[k] == data[k] for k in ("setup", "hold")), "Stale graph metrics")
        values.append(data)
    modes = {}
    for mode in ("hold", "setup"):
        rows = [d[mode] for d in values]
        modes[mode] = dict(worst_fs=min(r["worst_fs"] for r in rows),
                           max_abs_delta_fs=max(abs(r[k]) for r in rows for k in ("min_delta_fs", "max_delta_fs")),
                           sign_changes=sum(len(r["sign_changes"]) for r in rows),
                           outside_10fs=sum(r["outside_tolerance"] for r in rows))
    passed = all(r["worst_fs"] >= 0 and r["sign_changes"] == 0 for r in modes.values())
    return dict(**modes, passed=passed, corners=len(values))


def physical(mode, folder, views, record):
    data = read_json(folder / "report.json")
    require(data["views"] == digest(views / "report.json") and data["qualified"] is False
            and data["schema"] == f"pinwheel.timing-{mode}.v1", "Different view set")
    if mode == "precheck":
        file_record(folder, "precheck.json", data["precheck"])
        for literal, name in (("gds", "design.gds"), ("lef", "design.fp3.lef"), ("v", "signoff-views/implemented.v")):
            file_record(folder / "tt_submission", precheck.TOP + "." + literal, record["files"][name])
        for name, sha in precheck.METADATA.items():
            file_record(folder, name, sha)
        result = precheck.verify_run(folder, record["files"]["design.gds"])
        require(data["results"] == result, "Changed local precheck")
        return dict(passed=True, checks=len(precheck.CHECKS), decks=result["decks"])
    for name, sha in data["files"].items():
        file_record(folder, name, sha)
    if mode == "grid":
        result = tv.grid_result(folder, record)
        require(json.loads(json.dumps(result)) == data["results"], "Changed grid connectivity")
        return result
    if mode == "enclosure":
        file_record(folder / "inputs", Path(tv.DECK).name, tv.enclosure.ENCLOSURE_SUBSET)
        rules, items = tv.enclosure.drc_report(folder / "enclosure.xml", tv.DECK)
        require(rules == set(tv.enclosure.ENCLOSURE_RULES), "Missing enclosure categories")
        return dict(passed=not items, categories=len(rules), violations=items)
    tv.layout.check_journal(folder / "native-journal.json", read_json(folder / "native-result.json"), record["odb"])
    request = read_json(folder / "inputs/request.json")
    for alias, name in (("actual.gds", "design.gds"), ("actual.cdl", "complete-reference.cdl")):
        require(request["input_sha256"]["/input/" + alias] == record["files"][name], "Layout input changed")
    for check, name in (("antenna", "antenna.xml"), ("lvs", "lvs.lvsdb")):
        row = read_json(folder / (check + "-result.json"))
        file_record(folder, name, row["report_sha256"])
        require(row["result"] == data["results"][check], "Different layout result")
    antenna, lvs = (data["results"][k] for k in ("antenna", "lvs"))
    return dict(passed=bool(data["passed"] and lvs["passed"] and antenna["passed"]),
                antenna=antenna["violation_items"], lvs_pairs=len(lvs["circuits"]))


OPTIONAL = ("logic", "graph", "interface", "budget", "proof", "resistance",
            "views", "grid", "layout", "enclosure", "precheck")


def measured_margin(results, guard):
    """Compare the requested reserve with every supplied direct measurement."""
    profiles = [k for k in ("timing", "interface", "resistance") if k in results]
    worst = {}
    for mode in ("hold", "setup"):
        slack, group = min((results[k][mode + "_fs"], k) for k in profiles)
        worst[mode] = dict(fs=slack, group=group, pin=results[group][mode + "_pin"])
    return dict(measured_minima=worst, guard_fs=guard,
                measured_guard_met=all(row["fs"] >= guard for row in worst.values()))


def restore(args):
    """Resolve the named local inputs of a complete assessment without writing."""
    fields = ("attempt", "review", "transitions", "tag", *OPTIONAL)
    require(not any(getattr(args, k) for k in fields), "Do not override a saved assessment or its inputs")
    report = read_json(directory(args.replay) / "report.json")
    inputs = report["evidence"]
    require(report["schema"] == "pinwheel.timing-assessment.v1" and inputs.keys() == {"review", "transitions", *OPTIONAL},
            "Supply a complete assessment")
    args.attempt = report["attempt"]
    for key, row in inputs.items():
        file_record(directory(row["tag"]), "report.json", row["sha256"])
        setattr(args, key, row["tag"])
    return report


def assess(args):
    expected = restore(args) if args.replay else None
    require(args.attempt and args.review, "Supply --attempt and --review or --replay")
    require(bool(args.graph) == bool(args.transitions), "Supply both --graph and --transitions for replay")
    work = directory(args.attempt)
    review = directory(args.review)
    timing, trial = args.timing.resolve(strict=True), args.trial.resolve(strict=True)
    report = read_json(review / "report.json")
    before = tc.baseline(timing)
    chain, guard = lineage(work, before, trial)
    matrix, checks, state = tm.measured(work, timing, trial)
    require(report["attempt"] == work.name and report["route"] == state and
            report["matrix_sha256"] == tc.matrix_hash(matrix), "Reopen the correct route review")
    for name, sha in report["evidence"].items():
        file_record(review, name, sha)
    require(json.loads(json.dumps(checks)) == read_json(review / "checks.json"), "Measurement changed")
    reset = read_json(work / "extraction/receipt.json")["models"]
    reset_limits = [v["resets"] for v in reset.values() if "resets" in v]
    require(not state.get("reset_moves") or len(reset_limits) == len(tc.RC), "Reset loads missing")
    results = {"timing": stats(matrix, checks)}
    results["route"] = dict(markers=state["markers"], antenna=state["antenna"],
                            passed=not (state["markers"] or state["antenna"]
                                        or any(v["above_default_pf"] for v in reset_limits)))
    missing = [k for k in OPTIONAL if not getattr(args, k)]
    hashes = {"review": digest(review / "report.json")}
    for name in OPTIONAL:
        tag = getattr(args, name)
        if not tag:
            continue
        folder = directory(tag)
        hashes[name] = digest(folder / "report.json")
        if name == "logic":
            results[name] = logic(work, folder, state["hashes"], timing)
        elif name == "graph":
            require(args.transitions, "Supply --transitions for the measured graphs")
            folder_arcs = directory(args.transitions)
            hashes["transitions"] = digest(folder_arcs / "report.json")
            results[name] = native(work, review, folder, matrix, folder_arcs)
        elif name == "budget":
            require(args.graph and args.interface, "Supply --graph and --interface with --budget")
            verified = budget.build(folder, work / "timing", review, directory(args.graph),
                                    directory(args.interface), trial, create=False)
            results[name] = budget.summary(verified)
        elif name == "proof":
            require(args.budget, "Supply --budget with --proof")
            results[name] = proof.certify(directory(args.budget), "edge", folder, create=False)
        elif name == "resistance":
            require("interface" in results, "Supply --interface to compare the unchanged MAX cases")
            results[name] = stats(*itf.reopen(work, folder, matrix, trial, state, early))
        elif name == "interface":
            early, reports, _, data = interface.evidence(folder, work / "timing", review, trial)
            summary = stats(early, reports)
            summary.update(additional_chains=data["chains"], input_guard_fs=interface.GUARD,
                           passed=summary["passed"] and not data["chains"])
            results[name] = summary
        elif name == "views":
            views, record = folder, tv.validate(folder, timing)
            require(record["attempt"] == work.name and state["instances"] == record["instances"], "Wrong GDS")
            results[name] = dict(passed=True, gds=record["files"]["design.gds"], cdl=record["files"]["complete-reference.cdl"])
        else:
            require(args.views, "Supply associated view export")
            results[name] = physical(name, folder, views, record)
    failed = [k for k, v in results.items() if not v["passed"]]
    dossier = dict(schema="pinwheel.timing-assessment.v1", attempt=work.name, lineage=chain, checks=results,
                   evidence={k: dict(tag=getattr(args, k), sha256=v) for k, v in hashes.items()},
                   odb=state["hashes"]["design.odb"], matrix=report["matrix_sha256"],
                   **measured_margin(results, guard), missing=missing, failed=failed,
                   local_checks_passed=not (missing or failed), qualified_timing=False, tapeout_ready=False)
    if args.tag:
        write(tc.fresh(args.tag) / "report.json", dossier)
    if expected:
        require(json.loads(json.dumps(dossier)) == expected, "Recomputed assessment changed")
    print(json.dumps(dossier, indent=2, sort_keys=True))
    if args.require_all:
        require(dossier["local_checks_passed"], "Local checks incomplete or failed")
        require(dossier["measured_guard_met"], "Measured setup or hold missed the requested reserve")
    return dossier


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", help="Recheck a complete local assessment using its named evidence")
    for name in ("attempt", "review"):
        parser.add_argument("--" + name)
    for name in ("timing", "trial"):
        parser.add_argument("--" + name, type=Path, required=True)
    for name in OPTIONAL:
        parser.add_argument("--" + name, help=f"Local {name} evidence tag")
    parser.add_argument("--transitions", help="Per-transition export associated with --graph")
    parser.add_argument("--tag", help="Save report under a fresh tag, otherwise inspect only")
    parser.add_argument("--require-all", action="store_true", help="Require all checks and the measured reserve")
    assess(parser.parse_args())
