"""Re-export the actual timing ODB and check the resulting GDS and netlist.

Engineering work only. No deck, release file or release identity is replaced.
Use the same exporters and independent KLayout readers as the frozen macro.
"""
import argparse
import fcntl
from pathlib import Path
import shutil
import uuid

from streaming_8x4_e982_native import IMAGE, normalized_gds
import streaming_8x4_enclosure_admission as enclosure
from streaming_8x4_signoff_execute import owned_native
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_lef_format import canonicalize
from streaming_tt_signoff import write
from submission_precheck import CURRENT, PDK, ROOT, TOP, VIEWS, check_pdk, release
import submission_extract as rcx
import submission_layout as layout
import submission_precheck as precheck
import timing_closure as tc
import timing_readback
from timing_route import TYP

INTERFACE = "1bd2aae07c6a07e3f284fd66c8c385ae7b43a7ebe32906ed3385017b53b10da6"
GEOMETRY = {
    "allocation.json": "52e0022565f3c9957a82396665c279833f2122a44769cdd5fc3b4cef257271bc",
    "pdn.tcl": "429e69b45960affec815b89bdd0ac3afe68681198cf08fc3fe2c605b4fbe2517",
    "tt_block_8x4_pgvdd.def": "64b52f2150f699edc7fb500c2f486a51eca66fd91d3efb7347200bd2cf83a2ee",
}
CDL = "sg13cmos5l_stdcell/cdl/sg13cmos5l_stdcell.cdl"
LIB = "sg13cmos5l_stdcell/lib/sg13cmos5l_stdcell_typ_1p20V_25C.lib"
GDS = {
    "sg13cmos5l_stdcell/gds/sg13cmos5l_stdcell.gds": "038cfdf31cd31589dd5129e0f2c9bce6b5efa9f3d278408fa8f5f69cf07cb53b",
    "sg13cmos5l_io/gds/sg13cmos5l_io.gds": "878f95c7277b43d07b97687d0855bf79a9a9a9dc6ac23490c4c729eabdaa80ec",
}
CELLS = {**rcx.LEF, **GDS, LIB: TYP, CDL: "6354feb07a2e5a0f51ea44d782b8c8adc2dd477ca7fe3b0876f1a54717a66203"}
DRIVER = "scripts/streaming_8x4_signoff_execute.py"
DECK = "/work/export/inputs/maximal-enclosure-subset.drc"


def libraries(pdk):
    check_pdk(pdk)
    require((pdk / PDK / "SOURCES").read_text().split() == ["IHP-Open-PDK", CURRENT.pdk], "Wrong PDK")
    for name, sha in CELLS.items():
        file_record(pdk / PDK / "libs.ref", name, sha)
    for name, sha in layout.WORKER.items():
        file_record(ROOT, name, sha)


def config():
    base = f"/work/pdk/{PDK}/libs.ref/"
    tech = f"/work/pdk/{PDK}/libs.tech/klayout/tech/sg13cmos5l."
    corner = "nom_typ_1p20V_25C"
    lef = [base + name for name in rcx.LEF]
    return dict(DESIGN_NAME=TOP, RT_MAX_LAYER="Metal4", CLOCK_PERIOD=20, DEFAULT_CORNER=corner,
                CELL_CDLS=[base + CDL], CELL_LIBS={corner: [base + LIB]}, TECH_LEFS={corner: lef[0]},
                CELL_LEFS=lef[1:], CELL_GDS=[base + name for name in GDS], KLAYOUT_PROPERTIES=tech + "lyp",
                KLAYOUT_TECH=tech + "lyt", KLAYOUT_DEF_LAYER_MAP=tech + "map")


def execute(out, deps, mode, mounts):
    pdk = deps / "pdk"
    libraries(pdk)
    owner = str(uuid.uuid4())
    workspace = "/work/pg" if mode == "grid" else "/work/export"
    command = ["docker", "run", "--rm", "--pull", "never", "--name", "pinwheel-views-" + owner[:8],
               "--label", "org.pinwheel.streaming8_owner=" + owner, "--network", "none",
               "--cpus", "1", "--memory", "6g", "--memory-swap", "6g", "--pids-limit", "256",
               "--read-only", "--tmpfs", "/tmp:rw,size=512m", "--cap-drop", "ALL",
               "--security-opt", "no-new-privileges", "--env", "PYTHONDONTWRITEBYTECODE=1",
               "--env", "PYTHONPATH=/worker/scripts"]
    for source, target in ((out, workspace), (out / "inputs", workspace + "/inputs"),
                           (pdk, "/work/pdk"), (ROOT / "scripts", "/worker/scripts"),
                           (ROOT / "physical", "/worker/physical"), *mounts):
        command.extend(["--mount", f"type=bind,source={source},target={target}" + ("" if source == out else ",readonly")])
    command += ["--workdir", workspace, "--entrypoint"]
    if mode == "enclosure":
        command += ["klayout", IMAGE, "-b", "-r", DECK,
                    "-rd", "input=/input/design.gds", "-rd", "topcell=" + TOP,
                    "-rd", "report=/work/export/enclosure.xml", "-rd", "log=/work/export/enclosure-deck.log",
                    "-rd", "thr=1", "-rd", "threads=1", "-rd", "run_mode=deep"]
    elif mode == "guard-power":
        command += ["openroad", IMAGE, "-exit", "-threads", "1", "-metrics", "/work/export/metrics.json",
                    "/work/export/inputs/analysis.tcl"]
    elif mode == "grid":
        command += ["python3", IMAGE, "-B", "/worker/scripts/streaming_8x4_closure24_pg_lifetime.py",
                    "native-supervise"]
    else:
        require(mode in ("native-views", "native-layout"), "Unknown export worker")
        command += ["python3", IMAGE, "-B", "/worker/" + DRIVER, mode, "--request", "/work/export/inputs/request.json"]
    with (deps / "heavy.lock").open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not (deps / "cleanup-unconfirmed.json").exists(), "Review prior cleanup")
        run = owned_native(command, out, owner, 2100 if mode == "native-layout" else 900)
    require(run["status"] == "completed" and run["exit_code"] == 0
            and run["container_termination"]["status"] == "absent", "See " + str(out / "container.log"))
    libraries(pdk)


def source(source_odb):
    require(source_odb and digest(source_odb) == release.ODB, "Wrong frozen ODB")
    return source_odb, {"design.odb": release.ODB, "design.def": rcx.DEF, "implemented.v": VIEWS[TOP + ".v"]}


def routed(name, timing):
    path = tc.BASE / name
    require(path.resolve() == path and path.parent == tc.BASE, "Unexpected work directory")
    state = timing_readback.check(path, timing)
    require(state["markers"] == 0, "Route is unfinished")
    return path / "route/design.odb", state["hashes"]


def views(out, deps, timing, trial, attempt, reference):
    odb, hashes = routed(attempt, timing) if attempt else source(reference)
    inputs = out / "inputs"
    inputs.mkdir()
    for name, sha in GEOMETRY.items():
        root = deps / "support/tech" / PDK / "def" if name.endswith(".def") else ROOT / "physical/streaming_8x4"
        shutil.copyfile(root / name, inputs / name)
        file_record(inputs, name, sha)
    shutil.copyfile(trial / "views/actual-signal/connectivity.json", inputs / "reference.json")
    file_record(inputs, "reference.json", INTERFACE)
    write(inputs / "config.json", config())
    request = dict(schema="pinwheel.streaming-8x4-final-views-native-request.v1", source_odb="/input/actual.odb",
                   source_odb_sha256=hashes["design.odb"], resolved_config="/work/export/inputs/config.json",
                   resolved_config_sha256=digest(inputs / "config.json"), reference_sha256=INTERFACE,
                   top=TOP, input_sha256=GEOMETRY, qualified=False, physical_acceptance=False)
    write(inputs / "request.json", request)
    execute(out, deps, "native-views", [(odb, "/input/actual.odb"), (inputs, "/work/inputs")])
    native = read_json(out / "final-views-native.json")
    require(native["completed"] and native["source_odb_unchanged"] and
            native["source_odb_sha256"] == digest(odb) == hashes["design.odb"], "Wrong view source")
    file_record(out, "design.def", hashes["design.def"])
    file_record(out, "signoff-views/implemented.v", hashes["implemented.v"])
    file_record(out, "complete-reference.cdl", native["complete_cdl_sha256"])
    lef, summary = canonicalize((out / "signoff-views/implemented.lef").read_text())
    require(summary["top"] == TOP, "Different abstract LEF")
    (out / "design.fp3.lef").write_text(lef)
    names = ["design.def", "design.gds", "design.fp3.lef", "complete-reference.cdl", "native-geometry.json",
             "actual-signal/connectivity.json", "actual-signal/receipt.json", "actual-signal/inventory.json",
             "signoff-views/implemented.v", "signoff-views/implemented.power.v",
             "inputs/request.json", "inputs/config.json", "final-views-native.json", "native-report.json",
             "execution.json", "cdl-context.json"]
    records = {n: digest(out / n) for n in names}
    gds = normalized_gds(out / "design.gds")
    control = {}
    if not attempt:
        file_record(deps / "views", TOP + ".gds", release.GDS)
        control = dict(same_normalized_gds=gds == normalized_gds(deps / "views" / (TOP + ".gds")),
                       same_lef=records["design.fp3.lef"] == VIEWS[TOP + ".lef"],
                       same_cdl=records["complete-reference.cdl"] == layout.CDL)
    report = dict(schema="pinwheel.timing-views.v1", attempt=attempt, odb=hashes["design.odb"], cells=CELLS,
                  pdk=CURRENT.pdk, files=records, normalized_gds=gds, lef=summary, control=control,
                  instances=native["actual_instances"], terminal_bindings=native["actual_terminal_bindings"],
                  qualified=False)
    write(out / "report.json", report)
    print(out, report["instances"], "instances", control, gds)


def validate(directory, timing):
    require(directory.resolve() == directory and directory.parent == tc.BASE, "Bad view directory")
    report = read_json(directory / "report.json")
    require(report["schema"] == "pinwheel.timing-views.v1" and report["cells"] == CELLS
            and report["pdk"] == CURRENT.pdk and report["qualified"] is False, "Unexpected view record")
    if report["attempt"]:
        _, hashes = routed(report["attempt"], timing)
        require(report["odb"] == hashes["design.odb"] and report["files"]["design.def"] == hashes["design.def"]
                and report["files"]["signoff-views/implemented.v"] == hashes["implemented.v"], "Different route")
    else:
        require(report["odb"] == release.ODB, "Unknown reference")
    for name in ("design.gds", "complete-reference.cdl", "signoff-views/implemented.v", "design.fp3.lef",
                 "design.def", "inputs/request.json", "final-views-native.json"):
        file_record(directory, name, report["files"][name])
    require(read_json(directory / "final-views-native.json")["source_odb_sha256"] == report["odb"],
            "Wrong exported database")
    return report


def grid_checks(out, deps, directory, report):
    """Reopen the routed ODB and check both rails against the exported terminal census."""
    from streaming_8x4_closure24_pg_lifetime_context import native_module
    require(report["attempt"], "Use a derivative for this grid check")
    native = native_module()
    odb = tc.BASE / report["attempt"] / "route/design.odb"
    file_record(odb.parent, odb.name, report["odb"])
    for name in ("inventory.json", "receipt.json"):
        path = "actual-signal/" + name
        file_record(directory, path, report["files"][path])
    inputs = out / "inputs"
    inputs.mkdir()
    inventory = directory / "actual-signal/inventory.json"
    sha = read_json(inventory.parent / "receipt.json")["artifacts_sha256"]["inventory.json"]
    shutil.copyfile(inventory, inputs / "inventory.json")
    file_record(inputs, "inventory.json", sha)
    shutil.copyfile(directory / "inputs/reference.json", inputs / "reference.json")
    file_record(inputs, "reference.json", INTERFACE)
    rails = native.expected_rails(read_json(inventory))
    require(set(rails) == {"VGND", "VPWR"} and all(len(v["iterms"]) == report["instances"] and
            len(v["bterms"]) == 1 for v in rails.values()), "Incomplete rail inventory")
    request = dict(schema="pinwheel.streaming-8x4-power-grid-request.v1", source_odb="/work/target.odb",
                   source_odb_sha256=report["odb"], inventory_sha256=sha, reference_sha256=INTERFACE,
                   top=TOP, rails=rails, openroad_source_commit=native.COMMIT,
                   leaf_timeout_seconds=native.LEAF_SECONDS, outer_timeout_seconds=native.OUTER_SECONDS,
                   floorplanning=False, dont_require_terminals=False, qualified=False, physical_acceptance=False)
    write(inputs / "request.json", request)
    (out / "launch.py").write_text(native.LAUNCHER)
    execute(out, deps, "grid", [(odb, "/work/target.odb")])
    file_record(odb.parent, odb.name, report["odb"])
    result = grid_result(out, report)
    files = {str(p.relative_to(out)): digest(p) for p in sorted(out.rglob("*")) if p.is_file()}
    write(out / "report.json", dict(schema="pinwheel.timing-grid.v1", views=digest(directory / "report.json"),
                                     files=files, results=result, qualified=False))
    print(out, result["totals"], "both rails connected")


def grid_result(out, report):
    from streaming_8x4_closure24_pg_lifetime_context import native_module
    native = native_module()
    run = read_json(out / "execution.json")
    require(run["status"] == "completed" and run["exit_code"] == 0
            and run["container_termination"]["status"] == "absent", "Unfinished grid check")
    file_record(out / "inputs", "reference.json", INTERFACE)
    file_record(out / "inputs", "inventory.json", report["files"]["actual-signal/inventory.json"])
    require((out / "launch.py").read_text() == native.LAUNCHER, "Unexpected grid launcher")
    result, stats = native.native_result(out, {"source_odb": {"sha256": report["odb"]}})
    require(set(stats) == {"VGND", "VPWR"} and result["inventory_totals"]["instances"] == report["instances"],
            "Different grid or terminal inventory")
    return dict(passed=True, totals=result["inventory_totals"], rails=stats,
                shorts_checked=False, ir_drop_qualified=False)


def enclosure_subset(pdk):
    """Replay the reviewed 11 rules for enclosure warnings from detailed routing."""
    deck = pdk / PDK / "libs.tech/klayout/tech/drc/rule_decks/sg13cmos5l_maximal.drc"
    require(digest(deck) == enclosure.MAXIMAL_DECK, "Changed maximal deck")
    lines = deck.read_bytes().splitlines(keepends=True)
    ranges = [(1, 1453), (1464, 1464), (1467, 1467), (1473, 1473), (1480, 1480), (1482, 1482),
              (1484, 1485), (1494, 1494), (1501, 1502), (1545, 1547), (1549, 1549), (1572, 1574),
              (1584, 1584), (1589, 1589), (1627, 1627), (1629, 1629), (1647, 1647), (2199, 2207),
              (2212, 2220), (2225, 2233), (2238, 2246), (2310, 2316), (2328, 2334), (2346, 2352),
              (2913, 2918)]
    return b"".join(b"".join(lines[start - 1:end]) for start, end in ranges)


def enclosure_checks(out, deps, directory, report):
    inputs = out / "inputs"
    inputs.mkdir()
    deck = inputs / Path(DECK).name
    deck.write_bytes(enclosure_subset(deps / "pdk"))
    file_record(inputs, deck.name, enclosure.ENCLOSURE_SUBSET)
    execute(out, deps, "enclosure", [(directory / "design.gds", "/input/design.gds")])
    file_record(inputs, deck.name, enclosure.ENCLOSURE_SUBSET)
    file_record(directory, "design.gds", report["files"]["design.gds"])
    categories, items = enclosure.drc_report(out / "enclosure.xml", DECK)
    require(categories == set(enclosure.ENCLOSURE_RULES), "Different enclosure checks")
    require(all(not enclosure.DIAGNOSTIC.search((out / name).read_text())
                for name in ("container.log", "enclosure-deck.log")), "Enclosure diagnostics")
    evidence = ["inputs/" + deck.name, "execution.json", "enclosure.xml", "enclosure-deck.log", "container.log"]
    write(out / "report.json", dict(schema="pinwheel.timing-enclosure.v1", views=digest(directory / "report.json"),
                                     files={k: digest(out / k) for k in evidence}, rules=sorted(categories),
                                     violations=dict(items), passed=not items, qualified=False))
    print(out, len(categories), "supplementary checks", dict(items))
    require(not items, "Enclosure violations")


def layout_checks(out, deps, directory, report):
    files = report["files"]
    inputs = out / "inputs"
    inputs.mkdir()
    request = layout.request()
    request["source_odb_sha256"] = report["odb"]
    names = {"actual.gds": "design.gds", "actual.cdl": "complete-reference.cdl"}
    mounts = []
    for alias, name in names.items():
        request["input_sha256"]["/input/" + alias] = files[name]
        mounts.append((directory / name, "/input/" + alias))
    write(inputs / "request.json", request)
    execute(out, deps, "native-layout", mounts)
    for name in names.values():
        file_record(directory, name, files[name])
    require(request == read_json(inputs / "request.json"), "Layout request changed")
    layout.check_journal(out / "native-journal.json", read_json(out / "native-result.json"), report["odb"])
    results = {}
    for kind, title, suffix in [("antenna", "geometry", ".xml"), ("lvs", "lvs", ".lvsdb")]:
        data = read_json(out / (kind + "-result.json"))
        file_record(out, kind + suffix, data["report_sha256"])
        require(data["kind"] == title and data["reader_sha256"] == layout.WORKER["scripts/streaming_tt_layout.py"]
                and data["result"]["top"] == TOP, "Wrong native reader")
        results[kind] = data["result"]
    log = (out / "lvs.native.log").read_text()
    require("Selected NET_ONLY option: false" in log and "Comparison in strict port mode" in log
            and "flag_missing_ports enabled" in log, "LVS ports or transistor checks disabled")
    antenna, lvs = results["antenna"], results["lvs"]
    require(antenna["check_inventory_qualified"] and antenna["category_count"] == 23, "Antenna coverage")
    passed = antenna["passed"] and lvs["passed"] and "Congratulations! Netlists match." in log
    evidence = ["inputs/request.json", "execution.json", "native-journal.json", "native-result.json",
                "antenna.xml", "antenna-result.json", "lvs.lvsdb", "lvs.native.log", "lvs-result.json"]
    write(out / "report.json", dict(schema="pinwheel.timing-layout.v1", views=digest(directory / "report.json"),
                                     files={k: digest(out / k) for k in evidence}, results=results,
                                     passed=passed, qualified=False))
    print(out, "antenna", antenna["violations_by_category"], "LVS", lvs["passed"], len(lvs["circuits"]), "pairs")
    require(passed, "Layout findings require review")


def project(out, deps, directory, report):
    (out / "tt_submission").mkdir()
    (out / "docs").mkdir()
    expected = dict(precheck.METADATA)
    for name, sha in precheck.METADATA.items():
        file_record(ROOT, name, sha)
        shutil.copyfile(ROOT / name, out / name)
    for suffix, name in [("gds", "design.gds"), ("lef", "design.fp3.lef"), ("v", "signoff-views/implemented.v")]:
        target = f"tt_submission/{TOP}.{suffix}"
        expected[target] = report["files"][name]
        shutil.copyfile(directory / name, out / target)
    write(out / "tt_submission/pdk.json", {"PDK": PDK})

    def checked():
        require(read_json(out / "tt_submission/pdk.json") == {"PDK": PDK}, "Unexpected PDK")
        return [file_record(out, k, v) for k, v in expected.items()]

    gds = report["files"]["design.gds"]
    check_pdk(deps / "pdk")
    release.run_precheck(out, deps / "support", deps / "action", deps / "pdk", deps / "venv/bin/python",
                         (deps / "heavy.lock").resolve(strict=True), 4800, checked, gds,
                         revision=CURRENT, inventory=precheck.inventory)
    check_pdk(deps / "pdk")
    checked()
    results = precheck.verify_run(out, gds)
    write(out / "report.json", dict(schema="pinwheel.timing-precheck.v1", views=digest(directory / "report.json"),
                                     precheck=digest(out / "precheck.json"), results=results, qualified=False))
    print(out, "official local precheck passed", results["decks"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--timing", type=Path, required=True)
    parser.add_argument("--deps", type=Path, required=True)
    parser.add_argument("--trial", type=Path)
    target = parser.add_mutually_exclusive_group(required=True)
    target.add_argument("--attempt", help="Route tag to export")
    target.add_argument("--reference", type=Path, help="Control export from the frozen ODB")
    target.add_argument("--layout", help="GDS antenna and transistor LVS on this view tag")
    target.add_argument("--grid", help="Actual ODB rail connectivity on this derivative view tag")
    target.add_argument("--enclosure", help="Supplemental metal and via checks on this view tag")
    target.add_argument("--precheck", help="Local official checks on this view tag")
    args = parser.parse_args()
    deps = args.deps.resolve(strict=True)
    timing = args.timing.resolve(strict=True)
    checks = {"layout": layout_checks, "enclosure": enclosure_checks, "grid": grid_checks, "precheck": project}
    mode = next((key for key in checks if getattr(args, key)), None)
    if mode:
        directory = tc.BASE / getattr(args, mode)
        record = validate(directory, timing)
        checks[mode](tc.fresh(args.tag), deps, directory, record)
    else:
        require(args.trial, "Specify the frozen trial with public-pin reference")
        views(tc.fresh(args.tag), deps, timing, args.trial.resolve(strict=True), args.attempt,
              args.reference.resolve(strict=True) if args.reference else None)
