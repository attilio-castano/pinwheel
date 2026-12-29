"""Join the local guard-03 engineering evidence to its physical view identities.

Reopen the pinned timing replay, rerun the Lean host checks and rejoin
the source data for the guard-specific electrical and selector runs.
Nothing here is a hosted check, an allocation or fabrication signoff.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_guard_contacts as contacts
import submission_guard_current as current
import submission_guard_feeds as feeds
import submission_guard_geometry as geometry
import submission_guard_reset as reset
from submission_guard_power import local
from submission_precheck import GUARD, GUARD_VIEWS, PDK, TOP
import submission_selector as selector
import timing_arrivals as arrivals
from timing_closure import BASE, fresh
import timing_contract as gate
import timing_peer as peer
import timing_replay as replay

GDS = GUARD_VIEWS[TOP + ".gds"]
ROLE = ("geometry", "feeds", "reset", "selector")
SUMMARY = "guard-evidence.json"
LIMITS = "host-limits.tsv"


def identity(row):
    data = json.dumps(row, sort_keys=True, allow_nan=False, separators=(",", ":")).encode()
    return hashlib.sha256(data).hexdigest()


def files(root, records):
    for name, sha in records.items():
        file_record(root, name, sha)


def reopen(root):
    result = read_json(root / "report.json")
    require(result["design"] == GUARD and result["pins"] == GUARD_VIEWS, "Mismatched guard evidence")
    return result


def launch(record, budget):
    """Retain both the passing projection and the failing all-slot control."""
    samples = gate.slots.benchmark()
    obs = gate.benchmark("guard")
    data = gate.inputs(samples, *obs)
    ps = gate.tb.PS
    intervals = {}
    for area in ("row", "all"):
        bounds = gate.envelope(samples, area == "row", data, True)
        first, last = gate.region.window(bounds, guard=0)
        intervals[area] = [first, last]
        require((first <= 0 <= last) == record["aligned"][area]
                and (first <= 250 * ps <= last) == record["plus_250_ps"][area], "Wrong host interval")
    peak, cycle = bounds[:2]
    counts = {}
    for offset in (0, 250):
        accepted = []
        for loc, point in samples.items():
            bounds = gate.region.limits({gate.slots.SELECTED: point}, True, *data)
            valid = gate.region.window(bounds, guard=0)
            if valid and valid[0] <= offset * ps <= valid[1]:
                accepted.append(loc)
        counts[str(offset)] = dict(row=sum(loc[0] == gate.slots.SELECTED[0] for loc in accepted), all=len(accepted))
    require(counts == {"0": dict(row=12, all=18), "250": dict(row=12, all=52)}, "Review host placement")
    absolute = arrivals.benchmark("guard")
    limits = arrivals.thresholds(absolute)
    require(arrivals.check(absolute, limits, True, False)
            and arrivals.check(absolute, arrivals.projected("row", 0, 100), True, False)
            and not arrivals.check(absolute, arrivals.projected("all", 0, 100), False, False)
            and arrivals.check(absolute, arrivals.projected("all", 250, 100), False, False),
            "Unexpected absolute arrivals")
    loop = peer.extract(budget)
    require(loop == peer.benchmark("guard"), "Peer timing is for another chip")
    delay, stable = peer.window(peer.check(loop), cycles=5, reserve_ps=25)
    return dict(units_per_ps=ps, period_ps=20000, uncertainty_ps=250, launch_error_ps=100,
                fixed_checks=len(data[0]), arrival_checks=sum(len(v) for _, v in absolute[1].values()),
                accepted=counts, offset_windows=intervals, hold=peak - 250 * ps, setup=19750 * ps - cycle,
                peer=dict(pairs=len(peer.pairs(loop)), delay=delay, stable=stable, cycles=5, reserve_ps=25),
                projected=True, integrated=False), arrivals.render(limits)


def timing_reports(restored=None):
    """Read each pinned report from exactly one place. Never mask a local attempt."""
    record = replay.guard_record()
    require(record["qualified_timing"] is record["tapeout_ready"] is False and record["gds"] == GDS
            and len(record["inputs"]) == 40, "Wrong timing replay")
    missing = {tag for tag in record["inputs"] if not (BASE / tag).exists() and not (BASE / tag).is_symlink()}
    if restored is not None:
        restored = restored.absolute()
        require(restored.is_dir() and restored.resolve() == restored, "Use a real restored timing directory")
        require(missing and {p.name for p in restored.iterdir()} == missing,
                "Restore exactly the missing timing folders in a separate directory")
    else:
        require(not missing, f"Missing timing folders. Use --restored-timing for {sorted(missing)}")
    folders = {}
    for tag, sha in record["inputs"].items():
        folder = restored / tag if tag in missing else local(tag)
        require(folder.is_dir() and folder.resolve() == folder, "Invalid timing folder")
        file_record(folder, "report.json", sha)
        folders[tag] = folder
    return record, folders


def timing(restored=None):
    record, folders = timing_reports(restored)
    stock = read_json(folders["guard-review-03"] / "report.json")
    grid = read_json(folders["grid-" + GUARD] / "report.json")
    enclosure = read_json(folders["enclosure-" + GUARD] / "report.json")
    files(folders["grid-" + GUARD], grid["files"])
    files(folders["enclosure-" + GUARD], enclosure["files"])
    require(grid["results"]["passed"] is True and enclosure["passed"] is True and not enclosure["violations"]
            and grid["qualified"] is enclosure["qualified"] is False, "Grid or enclosure changed")
    contract = folders["contract-" + GUARD]
    files(contract, read_json(contract / "report.json")["artifacts"])
    folder = local("arrivals-" + GUARD)
    absolute = read_json(folder / "report.json")
    require(absolute["gds"] == GDS and absolute["replay"] == replay.PINS and absolute["holds"] == 2298
            and absolute["inputs"] == 27, "Wrong host source")
    file_record(folder, "arrivals.tsv", arrivals.BENCHMARKS["guard"])
    host, table = launch(record, folders["budget-" + GUARD])
    return dict(replay=replay.PINS, stock=stock["scenarios"]["stock"], limits=stock["worst_limit_counts"],
                edits=stock["edited"], reset_loads=stock["reset_loads"], selector_lead=record["selector_lead_cycles"],
                challenges=len(record["loaded_checks"]), grid=grid["results"]["totals"], enclosure=enclosure["rules"],
                host=host, qualified=False), table


def shuttle(deps, folder, parent):
    direct = selector.parent_views(parent, GUARD)
    placed = reopen(folder)
    require(placed["schema"] == "pinwheel.selector.v2" and placed["parent"] == digest(parent / "report.json")
            and placed["result"] == direct["wrapper"]["result"] and placed["codes"] == 1024
            and placed["board_exercised"] is placed["allocated"] is False and placed["original_rejected"] is True
            and placed["tri_state_model"] == selector.MODELS and placed["original_models"] == selector.PDK_MODELS
            and direct["preserved"] == placed["others_unknown"] == 51 and placed["address"] == 49
            and (direct["alternative"]["mux_id"], direct["alternative"]["blk_id"]) == gate.slots.SELECTED,
            "Different selector or parent")
    pin = TOP + ".v"
    udp = "sg13cmos5l_udp.v"
    inputs = placed["files"].copy()
    require(inputs.pop(pin) == GUARD_VIEWS[pin] and inputs.pop(udp) == selector.PDK_MODELS[udp]
            and inputs.keys() == {"tt_ctrl.nl.v", "tt_mux.nl.v", "others.v", "tt_user_module.v",
                                  "tt_top.v", "bridge.sv", "tt_defs.vh"}, "Selector files changed")
    files(deps / f"pdk/{PDK}/libs.ref/sg13cmos5l_stdcell/verilog", selector.PDK_MODELS)
    files(parent, {"fixed.yaml": selector.FIXED})
    files(folder, {**inputs, selector.LIB: selector.MODELS, "selector.bin": selector.TRACE})
    require((folder / "bridge.sv").read_text() == selector.bridge()
            and "Empty slot contaminated" in (folder / "original-select.log").read_text()
            and "$finish called" in (folder / "selector-select.log").read_text(), "Selector control changed")
    return dict(address=placed["address"], automatic=direct["index"]["added"]["address"], codes=placed["codes"],
                others=placed["others_unknown"], trace=placed["result"]["trace"], sensor=identity(placed["sensor"]),
                tri_state_model=selector.MODELS, allocated=False, board_exercised=False)


def electrical(deps, geo, feed):
    drawing, landing = reopen(geo), reopen(feed)
    dc = local(drawing["current"])
    dc_hash = digest(dc / "report.json")
    require(landing["current"] == dc.name and landing["current_sha256"] == drawing["current_sha256"] == dc_hash
            and drawing["qualified"] is landing["qualified"] is False, "Wrong electrical source")
    files(geo, drawing["files"])
    current.power.check_pdk(deps)
    measured = reopen(dc)
    rows = measured["cases"]
    slot = local(geometry.matrix(rows))
    require(slot.name == drawing["contacts"] == landing["contacts"], "Mixed contact assumptions")
    require(current.report([r["solver"] for r in rows]) == measured, "Power and geometry are for different cases")
    require(feeds.report(dc) == landing, "Changed terminal or landing data")
    contact = contacts.verify(slot)
    rails = contact["rails"]
    parent, projection = local(contact["parent"]), local(contact["projection"])
    contacts.check_projection(parent, projection)
    cases = {}
    for r in rows:
        label = r["case"] + ("-slot" if r["contacts"] else "-distributed")
        edge = landing["cases"][r["solver"]]
        require(r["solver_sha256"] == edge["solver_sha256"] and edge["above_single_contact"] == 0 and
                not any(v["above_single_via"] for v in edge["rails"].values()), "Review terminal currents")
        cases[label] = dict(power_w=r["power_w"]["total"], drop_mv=round(r["drop_mv"], 6),
                            edges=r["edges"], outside=r["outside_table"], over=r["over_limit"],
                            peak_ratio=r["peak_ratio"], pins=r["vcd_annotated"], loads=edge["loads"],
                            load_ma=edge["upper_ma"], landing_ma={k: v["upper_ma"] for k, v in edge["rails"].items()})
    metal = {rail: {k: details[k] for k in ("edges", "minimum_drawing_nm")} for rail, details in drawing["metal"].items()}
    require(sum(v["edges"] for v in metal.values()) == 92291 and not any(v["over"] for v in cases.values()),
            "Review metal coverage")
    summary = dict(cases=cases, metal=metal, vias=drawing["vias"], qualified=False, transient=False, ideal=True,
                   contacts={k: dict(landings=v["contacts"], nodes=len(v["nodes_um"])) for k, v in rails.items()},
                   process_spec=drawing["process_spec"]["sha256"])
    return summary, parent, (dc, slot, parent, projection)


def transient(deps, folder, timing_data):
    data = reopen(folder)
    require(reset.report(folder, deps) == data and data["qualified"] is False, "Reset evidence changed")
    for key, value in timing_data["reset_loads"].items():
        require(value["shared"] == data["shared"] and not value["above_default_pf"]
                and abs(data["peaks"][key]["load_pf"]["load_pf"] - value["worst_pf"]) < 1e-12,
                "Reset inventory and timing disagree")
    results = list(data["results"].values())
    return dict(networks=data["networks"], pins=data["pins_checked"], shared=data["shared"], fanout=data["fanout"],
                peak_pf=data["peaks"]["MAX"]["load_pf"]["load_pf"], cases=sorted(data["results"]),
                captures=sum(r["captures"] for r in results), settled90_ns=round(max(r["settled90_ns"] for r in results), 6),
                min_fraction=round(min(r["minimum_active_ratio"] for r in results), 8), quiet=data["coupling_held_quiet"],
                ramp_ns=data["ramp_ns"], first_edge_ns=data["first_edge_ns"], qualified=False)


def evaluate(deps, tags, restored=None):
    require(tags.keys() == set(ROLE), "Missing guard evidence selection")
    geo, feed, pins, mux = [local(tags[name]) for name in ROLE]
    timing_data, table = timing(restored)
    print("Checked the 40-input timing replay, host launch intervals and peer aperture", flush=True)
    activity, parent, more = electrical(deps, geo, feed)
    print("Recomputed all four DC results and landing bounds", flush=True)
    reset_data = transient(deps, pins, timing_data)
    board = shuttle(deps, mux, parent)
    print("Checked reset trees, six transients, parent and selector", flush=True)
    sources = {p.name: digest(p / "report.json") for p in (geo, feed, pins, mux, *more, local("replay-pins-" + GUARD))}
    result = dict(schema="pinwheel.guard-engineering.v1", design=GUARD, pins=GUARD_VIEWS,
                  limits_sha256=hashlib.sha256(table.encode()).hexdigest(), timing=timing_data,
                  power=activity, reset=reset_data, selector=board, qualified=False, hosted=False, submitted=False)
    return dict(schema="pinwheel.guard-engineering-inputs.v1", tags=tags, sources=sources, checks=identity(result)), result, table


# Accepted semantic result for these three layout views. Runtime paths and
# elapsed times belong in the input manifest, outside this stable digest.
REVIEWED = "53373cb71b70f40e73dca756683470674b1b8a2b205ec813d8453f38a56053fb"
SOURCES = "guard-sources.json"


def readback(out, design, demo):
    require(design == GUARD, "Engineering evidence requires guard-03")
    record = read_json(out / SOURCES)
    summary = reopen_summary(out)
    require(record["schema"] == "pinwheel.guard-engineering-inputs.v1" and record["checks"] == REVIEWED
            and record["tags"].keys() == set(ROLE) and set(record["tags"].values()) <= record["sources"].keys()
            and record["sources"]["replay-pins-" + GUARD] == replay.PINS and len(record["sources"]) == 9,
            "Wrong engineering evidence selection")
    require(summary["selector"]["trace"] == demo["trace"] and summary["selector"]["sensor"] == identity(demo["sensor"]),
            "Shuttle projection and packaged sensor or trace differ")
    return dict(summary, sources_sha256=digest(out / SOURCES), summary_sha256=digest(out / SUMMARY))


def reopen_summary(directory):
    summary = read_json(directory / SUMMARY)
    require(identity(summary) == REVIEWED and summary["design"] == GUARD and summary["pins"] == GUARD_VIEWS
            and summary["hosted"] is summary["qualified"] is summary["submitted"] is False,
            "Changed guard engineering result")
    file_record(directory, LIMITS, summary["limits_sha256"])
    return summary


def attach(out, folder, design, demo):
    manifest = read_json(folder / "report.json")
    for name, sha in manifest["sources"].items():
        file_record(local(name), "report.json", sha)
    for src, dst in ((SUMMARY, SUMMARY), (LIMITS, LIMITS), ("report.json", SOURCES)):
        with (folder / src).open("rb") as original, (out / dst).open("xb") as copy:
            shutil.copyfileobj(original, copy)
    require(manifest == read_json(out / SOURCES), "Evidence changed during copy")
    return readback(out, design, demo)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--deps", type=Path, required=True)
    parser.add_argument("--verify", action="store_true")
    parser.add_argument("--restored-timing", type=Path, help="separate directory with the missing timing folders")
    for item in ROLE:
        parser.add_argument("--" + item)
    args = parser.parse_args()
    tags = {item: getattr(args, item) for item in ROLE}
    if args.verify:
        require(not any(tags.values()), "Use the existing input set for verification")
        out = local(args.tag)
        tags = read_json(out / "report.json")["tags"]
    else:
        require(all(tags.values()), "Specify geometry, feeds, reset and selector")
        out = fresh(args.tag)
    manifest, result, limits = evaluate(args.deps.resolve(strict=True), tags, args.restored_timing)
    if not args.verify:
        write(out / SUMMARY, result)
        (out / LIMITS).write_text(limits)
        write(out / "report.json", manifest)
    require(read_json(out / "report.json") == manifest and read_json(out / SUMMARY) == result
            and (out / LIMITS).read_text() == limits, "Engineering replay changed")
    print(out, identity(result))
    if args.verify:
        reopen_summary(out)


if __name__ == "__main__":
    main()
