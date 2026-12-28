"""Retry selected routes with optional interface delays or antenna diodes on a copy."""
import argparse
from pathlib import Path
import re
import subprocess

from streaming_8x4_e982_fanout_trial import def_nets, terminals
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_precheck import ROOT
from submission_extract import inventory
import timing_antenna as antenna
import timing_closure as tc
import timing_cut
import timing_ingress
import timing_interface
import timing_output
import timing_readback
import timing_reserve
import timing_shield
import timing_sites
import timing_route as route

INPUT_WORKER = ROOT / "scripts/timing_input_cells.py"
OUTPUT_WORKER = ROOT / "scripts/timing_output_cells.py"
DIODE_WORKER = ROOT / "scripts/timing_antenna.py"
RELOCATE = ROOT / "scripts/timing_relocate.py"
RESIZE_WORKER = ROOT / "scripts/timing_resize.py"


def select(work, review, inspection, threshold):
    """Prefer a wire-only repair. Never alter the clock or the STA derate."""
    report = read_json(review / "report.json")
    require(report["attempt"] == work.name and report["route"]["request_sha256"] == digest(work / "request.json"),
            "Wrong route review")
    file_record(review, "checks.json", report["evidence"]["checks.json"])
    files = report["route"]["hashes"]
    for k in ("edits.json", "design.def", "design.odb"):
        file_record(work / "route", k, files[k])
    _, _, records = def_nets((work / "route/design.def").read_bytes())
    pins = {i + "/" + port: name for name, rec in records.items() for i, port in terminals(rec) if i != "PIN"}
    flagged = set()
    for key, check in read_json(review / "checks.json").items():
        name = key + ".log"
        file_record(work / "timing/results", name, check["log_sha256"])
        log = (work / "timing/results" / name).read_text()
        for line in log.splitlines():
            if "(VIOLATED)" in line and line.split()[0] in pins:
                flagged.add(pins[line.split()[0]])
    edits = read_json(work / "route/edits.json")
    split = {r[k] for r in [*edits["edits"], *timing_readback.secondary(edits)] for k in ("source", "branch")}
    model = read_json(work / "extraction/receipt.json")["models"]["MAX"]
    folder = work / "extraction/results"
    file_record(folder, "MAX.spef", model["extracted_sha256"])
    caps = {k.decode().replace(r"\.", "."): c for k, c in
            inventory((folder / "MAX.spef").read_bytes(), model["nets"]).items()}
    long = {name for name in split if caps[name] >= threshold}
    if inspection:
        prior = read_json(inspection / "request.json")
        require(prior["parent_odb_sha256"] == files["design.odb"] and prior["inspect"], "Wrong antenna inspection")
        antenna = inspection / "route/before.rpt"
    else:
        antenna = work / "route/after.rpt"
    antennas = set(re.findall(r"^Net: (\S+)$", antenna.read_text(), re.M)) if report["route"]["antenna"] else set()
    require(len(antennas) == report["route"]["antenna"], "Antenna coverage mismatch")
    print(len(long), "long", len(flagged), "electrical", len(antennas), "antenna", flush=True)
    result = sorted(long | flagged | antennas)
    require(all(b"+ USE SIGNAL" in records[k] and b"+ ROUTED" in records[k] for k in result),
            "Unexpected or protected route")
    return result


def input_evidence(work, review, report, trial, finish=False):
    for path in (review, report):
        require(path.parent == tc.BASE and path.resolve() == path, "Invalid input evidence directory")
    data = timing_interface.evidence(report, work / "timing", review, trial)[-1]
    require(data["chains"], "No new input cells required")
    extra = {}
    if finish:
        parent = read_json(work / "request.json")
        result = read_json(review / "report.json")
        file_record(review, "screen.json", result["evidence"]["screen.json"])
        screen = read_json(review / "screen.json")
        file_record(review, "windows.tsv", screen["output_sha256"])
        matrix, _ = timing_interface.tg.inputs(work / "timing", review)
        options = tc.CATALOGUES[parent["catalogue"]]
        require(screen["matrix_sha256"] == data["original"] and screen["guard_fs"] == parent["guard_fs"]
                and screen["assumptions_fs"] == {k: list(v) for k, v in options.items()},
                "Wrong follow-up screen")
        cells = tc.verify_choices((review / "windows.tsv").read_text(), matrix, options, parent["guard_fs"])
        extra = {pin: c for pin, c in cells.items() if c != "keep"}
        require(extra and all(c == "buf_1" and p.endswith("/D") for p, c in extra.items())
                and not parent["choices"].keys() & extra.keys(), "Require new private D buffers only")
    return dict(review=review.name, report=report.name, sha256=digest(report / "report.json"),
                chains=data["chains"], extra=extra)


def check_insertion(parent, work, insertion):
    old, new = [read_json(root / "route/edits.json") for root in (parent, work)]
    count = len(old["edits"])
    extra = new["edits"][count:]
    require("inputs" not in old and new.keys() == old.keys() | {"inputs"}
            and all(old[k] == new[k] for k in old.keys() - {"removed", "refill", "edits"})
            and new["edits"][:count] == old["edits"] and len(extra) == len(insertion["extra"])
            and {r["pin"]: r["kind"] for r in extra} == insertion["extra"]
            and new["refill"][:len(old["refill"])] == old["refill"]
            and set(old["removed"]) <= set(new["removed"]), "Disturbed a previous repair")
    timing_readback.inputs.verify(new, insertion["chains"])


def protection(work, count):
    report = work / "route/after.rpt"
    hits = antenna.violations(report.read_text(), count)
    require(hits, "No antenna target")
    cells = antenna.plan(hits, read_json(work / "route/edits.json"))
    return dict(cells=cells, report_sha256=digest(report))


def check_protection(parent, work, request):
    old, new = [read_json(root / "route/edits.json") for root in (parent, work)]
    prior = old.get("diodes", [])
    addition = protection(parent, request["parent_antenna"])
    require(request["protection"] == addition and new.keys() == old.keys() | {"diodes"}
            and all(old[k] == new[k] for k in old.keys() - {"removed", "refill", "diodes"})
            and new["diodes"][:len(prior)] == prior
            and new["refill"][:len(old["refill"])] == old["refill"]
            and set(old["removed"]) <= set(new["removed"])
            and request["protected"] == read_json(parent / "request.json").get("protected", []) + addition["cells"],
            "Changed prior edits or protection plan")
    antenna.verify(new, request["protected"])


def check_reserve(parent, work, request):
    old, new = [read_json(root / "route/edits.json") for root in (parent, work)]
    extra = request["reserve"]
    require("pads" not in old and new.keys() == old.keys() | {"pads"}
            and all(old[k] == new[k] for k in old.keys() - {"removed", "refill"})
            and new["refill"][:len(old["refill"])] == old["refill"]
            and set(old["removed"]) <= set(new["removed"])
            and [r["pin"] for r in new["pads"]] == request["pads"] == extra["pins"]
            and request["reserve_fs"] == extra["guard_fs"] > request["guard_fs"],
            "Changed earlier repairs or reserve plan")


def check_extension(parent, work, request):
    old, new = [read_json(root / "route/edits.json") for root in (parent, work)]
    previous = read_json(parent / "request.json")
    extra = request["extend"]["extra"]
    leaves = request["extend"].get("leaves", {})
    require("leaves" not in old and leaves == request.get("leaves", {}), "Different D request")
    timing_readback.check_leaves(new, leaves)
    require(extra and not previous.get("extension") and extra == request["extension"]
            and request["chains"] == previous["chains"]
            and new.keys() == old.keys() | ({"leaves"} if leaves else set())
            and all(old[k] == new[k] for k in old.keys() - {"inputs", "removed", "refill"})
            and new["refill"][:len(old["refill"])] == old["refill"]
            and set(old["removed"]) <= set(new["removed"])
            and all(stage in new["inputs"] for stage in old["inputs"]), "Changed previous input repairs")
    timing_readback.inputs.verify(old, request["chains"])
    timing_readback.inputs.verify(new, request["chains"], extra)


def check_outputs(parent, work, request):
    old, new = [read_json(root / "route/edits.json") for root in (parent, work)]
    require("outputs" not in old and new.keys() == old.keys() | {"outputs"}
            and request["output_screen"]["depth"] == request["output_depth"] > 0
            and not read_json(parent / "request.json").get("output_depth")
            and all(old[k] == new[k] for k in old.keys() - {"removed", "refill"})
            and new["refill"][:len(old["refill"])] == old["refill"]
            and set(old["removed"]) <= set(new["removed"]), "Changed previous input or register repairs")
    timing_readback.outputs.verify(new, request["output_depth"])


def check_resize(parent, work, request):
    old, new = [read_json(root / "route/edits.json") for root in (parent, work)]
    cells = request["resize_screen"]["cells"]
    timing_readback.resize.verify(new, cells)
    fillers = {r["filler"] for r in new["resized"]}
    require("resized" not in old and not read_json(parent / "request.json").get("sized_cells")
            and cells == request["sized_cells"] and not fillers.intersection(old["removed"])
            and new == dict(old, resized=new["resized"], removed=sorted(old["removed"] + list(fillers))),
            "Buffer sizing changed an earlier edit")


def check_shield(parent, work, request):
    old, new = [read_json(root / "route/edits.json") for root in (parent, work)]
    cells = request["mix_screen"]["cells"]
    bank = request.get("bank_sites", False)
    extra = {"mixed", "bank_sites"} if bank else {"mixed"}
    layout = timing_readback.relocate
    count = len(layout.placement(new)[0]) if bank else 0
    require(len(new["moves"]) == len(old["moves"]) + count
            and new["moves"][:len(old["moves"])] == old["moves"], "Changed prior reset trees")
    timing_readback.relocate.verify(new, bank)
    require("resized" in old and not read_json(parent / "request.json").get("mixed_cells")
            and "mixed" not in old and new.keys() == old.keys() | extra
            and cells == request["mixed_cells"] and cells
            and all(old[k] == new[k] for k in old.keys() - {"removed", "refill", "moves"})
            and new["refill"][:len(old["refill"])] == old["refill"]
            and set(old["removed"]) <= set(new["removed"]), "Changed an earlier repair")
    timing_readback.check_mixed(new, cells)


def run(work, timing, deps, out, nets=(), adjustment=0.0, guide_um=0, insertion=None, protect=False,
        reserve=None, extend=None, outputs=None, resize=None, shield=None, bank=False):
    current = timing_readback.check(work, timing)
    require(current["markers"] == 0, "Start from a completed route")
    plan = read_json(work / "request.json")
    parent = work / "route"
    liberty = timing / "inputs/sg13cmos5l_stdcell_typ_1p20V_25C.lib"
    require(digest(liberty) == route.TYP == plan["lib_sha256"], "Unexpected Liberty")
    require(guide_um == 0 or 100 <= guide_um <= 1000, "Unexpected guide distance")
    changes = sum(map(bool, (protect, insertion, reserve, extend, outputs, resize, shield)))
    require(changes <= 1, "Separate cell insertion passes")
    diodes = protection(work, current["antenna"]) if protect else None
    request = dict(plan, parent=work.name, parent_request_sha256=current["request_sha256"],
                   parent_odb_sha256=current["hashes"]["design.odb"],
                   parent_edits_sha256=current["hashes"]["edits.json"], parent_antenna=current["antenna"],
                   worker_sha256=digest(route.WORKER), inspect=not (nets or changes),
                   mix_screen=shield, resize_screen=resize, resize_worker_sha256=digest(RESIZE_WORKER),
                   output_screen=outputs, output_worker_sha256=digest(OUTPUT_WORKER),
                   reroute=sorted(nets), reserve=reserve, extend=extend,
                   insert_inputs=insertion, input_worker_sha256=digest(INPUT_WORKER),
                   protection=diodes, diode_worker_sha256=digest(DIODE_WORKER),
                   guide_um=guide_um, guides_sha256=digest(route.GUIDES),
                   adjustment=adjustment, source_commit=subprocess.check_output(
                       ["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip())
    if reserve:
        require(not plan.get("pads") and reserve["guard_fs"] > plan["guard_fs"], "Expected a higher reserve")
        request.update(pads=reserve["pins"], reserve_fs=reserve["guard_fs"])
    if extend:
        require(plan.get("chains") and not plan.get("extension"), "Expected a single measured prefix")
        request.update(extension=extend["extra"])
        if extend.get("leaves"):
            request.update(leaves=extend["leaves"])
    if outputs:
        require(not plan.get("output_depth"), "Output delays already present")
        request.update(output_depth=outputs["depth"])
    if resize:
        require(not nets and not current["antenna"] and plan.get("output_depth") == 2
                and not plan.get("sized_cells"), "Expected an intact output repair")
        request.update(sized_cells=resize["cells"])
    if bank:
        require(shield and not plan.get("bank_sites"), "Bank placement requires the shield pass")
        request.update(bank_sites=True, relocate_sha256=digest(RELOCATE))
    if shield:
        require(not nets and not current["antenna"] and plan.get("sized_cells") and not plan.get("mixed_cells"),
                "Expected an intact resized layout")
        request.update(mixed_cells=shield["cells"])
    if diodes:
        request["protected"] = plan.get("protected", []) + diodes["cells"]
    if insertion:
        require(not plan.get("chains"), "The input chains are already present")
        request["chains"] = insertion["chains"]
        request["choices"] = plan["choices"] | insertion["extra"]
    write(out / "request.json", request)
    route.launch(out, parent / "design.odb", liberty, deps, edits=parent / "edits.json")
    for k, sha in current["hashes"].items():
        file_record(parent, k, sha)
    require((not bank or digest(RELOCATE) == request["relocate_sha256"]) and
            digest(route.WORKER) == request["worker_sha256"] and
            digest(route.GUIDES) == request["guides_sha256"] and
            digest(DIODE_WORKER) == request["diode_worker_sha256"] and
            digest(INPUT_WORKER) == request["input_worker_sha256"] and
            digest(RESIZE_WORKER) == request["resize_worker_sha256"] and
            digest(OUTPUT_WORKER) == request["output_worker_sha256"], "Routing program changed")
    if not request["inspect"]:
        new = timing_readback.check(out, timing)
        if insertion:
            check_insertion(work, out, insertion)
        elif diodes:
            check_protection(work, out, request)
        elif reserve:
            check_reserve(work, out, request)
        elif extend:
            check_extension(work, out, request)
        elif outputs:
            check_outputs(work, out, request)
        elif resize:
            check_resize(work, out, request)
        elif shield:
            check_shield(work, out, request)
        else:
            require(new["hashes"]["edits.json"] == request["parent_edits_sha256"] and
                    new["hashes"]["implemented.v"] == current["hashes"]["implemented.v"],
                    "Wire repair changed the netlist")
        print(out, len(nets), "selected nets", new["antenna"], "antenna")
    else:
        print(out, "see route/before.rpt")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--timing", required=True, type=Path)
    parser.add_argument("--deps", required=True, type=Path)
    parser.add_argument("--adjustment", type=float, choices=[0.0, 0.1, 0.2, 0.3], default=0.0)
    parser.add_argument("--nets", type=Path)
    parser.add_argument("--review")
    parser.add_argument("--inspection")
    parser.add_argument("--protect", action="store_true", help="Add diodes to flagged private D repairs")
    parser.add_argument("--reserve", help="Use all choices in this checked timing_reserve screen")
    parser.add_argument("--extend", help="Apply a complete timing_ingress screen to this parent")
    parser.add_argument("--bank-sites", action="store_true", help="Reuse measured reset sites for the NOR bank")
    parser.add_argument("--shield", help="Apply a verified timing_shield private register screen")
    parser.add_argument("--resize", help="Apply the two buffers selected by a passing timing_cut screen")
    parser.add_argument("--outputs", help="Apply uniform output delays from a measured timing_output screen")
    parser.add_argument("--interface", help="Add the input chains from this parent's early input experiment")
    parser.add_argument("--finish-guard", action="store_true",
                        help="Also add remaining private D buffers from the parent review")
    parser.add_argument("--trial", type=Path, help="Original trial for a measurement-driven pass")
    parser.add_argument("--threshold", type=float, default=0.08, help="MAX wire pF on edited D branches")
    parser.add_argument("--guide-um", type=int, default=0, help="Localize long detours above this length")
    args = parser.parse_args()
    work = tc.BASE / args.attempt
    require(work.resolve() == work and work.parent == tc.BASE, "Invalid route")
    require(not (args.review and args.nets), "Choose a measured selection or a fixed list")
    names = read_json(args.nets) if args.nets else []
    if args.review:
        names = select(work, tc.BASE / args.review, tc.BASE / args.inspection if args.inspection else None,
                       args.threshold)
    require(type(names) is list and len(set(names)) == len(names) <= 500, "Check net selection")
    insertion = None
    require(not args.finish_guard or args.interface, "Use --finish-guard with the input insertion pass")
    if args.interface:
        require(args.review and args.trial, "Supply --review and --trial for --interface")
        insertion = input_evidence(work, tc.BASE / args.review, tc.BASE / args.interface, args.trial.resolve(),
                                   args.finish_guard)
    require(not (args.reserve or args.extend or args.outputs) or args.trial, "Supply the original --trial")
    reserve = timing_reserve.verify(args.reserve, work, args.trial.resolve()) if args.reserve else None
    extend = timing_ingress.verify(args.extend, work, args.trial.resolve()) if args.extend else None
    outputs = timing_output.verify(args.outputs, work, args.trial.resolve()) if args.outputs else None
    resize = timing_cut.verify(args.resize, work) if args.resize else None
    trial = args.trial.resolve() if args.trial else None
    if args.shield:
        timing_sites.preflight(work, args.timing.resolve(strict=True), args.shield)
    shield = timing_shield.verify(args.shield, work, trial) if args.shield else None
    require(not args.review or names or insertion or args.protect or reserve or extend or outputs or resize or shield,
            "No route changes selected")
    run(work, args.timing.resolve(), args.deps.resolve(strict=True), tc.fresh(args.tag), names,
        args.adjustment, args.guide_um, insertion, args.protect, reserve, extend, outputs, resize, shield, args.bank_sites)
