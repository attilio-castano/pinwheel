"""Re-extract the frozen DEF with the current Ciel LEFs and archived draft CMOS5L RC rules."""
import argparse
import hashlib
import math
from pathlib import Path
import re
import shutil

from streaming_8x4_draft_rc_timing import RULE_SHA
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from timing_staging import copy_input
from submission_precheck import CURRENT, PDK, ROOT, TOP, VIEWS, check_pdk, release
from submission_stock import STOCK
import submission_timing as timing

DEF = "0ebc4418da924037d2c9cb5beeff5a7d9c830b5ca8091a5cdf1616b790475962"
LEF = {
    "sg13cmos5l_stdcell/lef/sg13cmos5l_tech.lef": "d16bb609a966ce4463e18c30a7bcd44c925d793a51ab47a259b5acc0ba49ed47",
    "sg13cmos5l_stdcell/lef/sg13cmos5l_stdcell.lef": "c47c436758ae87288324aa1f5a84fcc8faf813bf19df1a400b32258fff4e1219",
    "sg13cmos5l_io/lef/sg13cmos5l_io.lef": "89e551d9cca33e0b467d3bd1817c4c48dfc268ea3517858f21bbd72ed06bcc6a",
}
VERSIONS = {
    "reference": (timing.coverage.IMAGE, "b2159d4a99a9b236a6e95bbf6efc88bcfd2b843df273e97f169b456bc3b0453b"),
    "current": (STOCK.image, "c561f74fe60e3e8e97aedb03176a14f8718a861aeb24cdbf3ab82f7912098815"),
}
SCRIPTS = ("/nix/store/nm5xp3zdgz01fd84grzfasb28mhpfvas-python3-3.14.10-env/"
           "lib/python3.14/site-packages/librelane/scripts")
STA = "880b34ad0aada0f37694780118efb1b2ee9369cb8ea376cae282997373d7cf0c"
IO = {
    "sg13cmos5l_io_fast_1p32V_3p6V_m40C.lib": "5c4176e1c7cb5cffbb76aced29a57a45971b38567e37c5e552a2acc73020da68",
    "sg13cmos5l_io_slow_1p08V_3p0V_125C.lib": "77ed504bcf52862811d3eff8382b5f4f5a38a386f161a82722e4f3832d61af0b",
    "sg13cmos5l_io_typ_1p2V_3p3V_25C.lib": "024eb5be8858aca1416cf7bdccb91b25e5b1951a5ea5b242968047a2bd26d9f3",
}
# Match the two versions of librelane/scripts/openroad/rcx.tcl with
# RCX_MERGE_VIA_WIRE_RES=true. No changes to extraction defaults or geometry.
RCX = r"""
read_lef -tech sg13cmos5l_tech.lef
read_lef -library sg13cmos5l_stdcell.lef
read_lef -library sg13cmos5l_io.lef
read_def design.def
define_process_corner -ext_model_index 0 CURRENT_CORNER
set rules "$::env(MODEL).rules"
if {$::env(REVISION) eq "reference"} {
    extract_parasitics -ext_model_file $rules -lef_res
} else {
    set_extraction_rules_file $rules
    extract_parasitics -lef_res
}
write_spef "/results/$::env(MODEL).spef"
puts "PINWHEEL_EXTRACTION_COMPLETE $::env(MODEL)"
"""


def stage(out, trial, deps, revision):
    root = out / "inputs"
    root.mkdir()
    (out / "results").mkdir()
    check_pdk(deps / "pdk")
    sources = [(trial / "views/design.def", DEF)]
    sources.extend((deps / "pdk" / PDK / "libs.ref" / rel, value) for rel, value in LEF.items())
    sources.extend((trial / "timing/inputs/rules" / (model + ".rules"), value)
                   for model, value in RULE_SHA.items())
    for source, sha in sources:
        shutil.copyfile(source, root / source.name)
        file_record(root, source.name, sha)
    require(b"Via1_DC2L" not in (root / "design.def").read_bytes(), "Review the changed Metal1 via enclosure")
    (root / "extract.tcl").write_text(RCX)
    shutil.copyfile(Path(timing.__file__).with_name("submission_sta_native.py"), root / "worker.py")
    inputs = {"/work/" + path.name: digest(path) for path in root.iterdir()}
    tasks = [dict(name=m, probe="extract.tcl", env=dict(MODEL=m, REVISION=revision)) for m in RULE_SHA]
    plan = root / "plan.json"
    write(plan, dict(inputs=inputs, tasks=tasks, openroad_sha256=VERSIONS[revision][1]))
    return digest(plan)


def spef_data(data, top=TOP):
    """Remove exactly the two provenance records for a data-only comparison."""
    require(data.count(b"*DATE ") == data.count(b"*VERSION ") == 1
            and data.count(b'*DESIGN "' + top.encode() + b'"') == 1, "Unexpected SPEF header")
    header, separator, payload = data.partition(b"*NAME_MAP\n")
    require(separator and b"*DATE " in header and b"*VERSION " in header, "Bad SPEF metadata placement")
    normalized, n = re.subn(rb'^\*(?:DATE|VERSION) "[^"\n]*"\n', b"", header, flags=re.M)
    require(n == 2, "Bad SPEF metadata")
    h = hashlib.sha256(normalized + separator)
    h.update(payload)
    return h.hexdigest()


def inventory(data, expected=41787):
    require(data.count(b"*C_UNIT 1 PF\n") == data.count(b"*C_UNIT ") == 1, "Unexpected capacitance units")
    pairs = re.findall(rb"^\*D_NET (\*\d+) ([\d.eE+-]+)$", data, re.M)
    require(len(dict(pairs)) == len(pairs) == data.count(b"*D_NET ") == data.count(b"*END") == expected,
            "Incorrect extracted net inventory")
    ids = names(data)
    require(all(k in ids for k, _ in pairs), "Unmapped extracted net")
    result = {ids[k]: float(v) for k, v in pairs}
    require(len(result) == expected and all(math.isfinite(c) and c >= 0 for c in result.values()),
            "Duplicate extracted net or invalid total capacitance")
    return result


def names(data):
    rows = re.findall(rb"^\*(\d+) ([^\n]+)$", data.split(b"*D_NET ", 1)[0], re.M)
    result = {b"*" + k: v for k, v in rows}
    require(len(result) == len(rows) and bool(result), "Bad SPEF name map")
    return result


def compare(before, after):
    lhs = before.read_bytes()
    rhs = after.read_bytes()
    old, new = inventory(lhs), inventory(rhs)
    require(old.keys() == new.keys(), "Changed extracted net names")
    delta = {name: new[name] - v for name, v in old.items()}
    worst = max(delta, key=lambda k: abs(delta[k]))
    normalized = spef_data(rhs)
    return dict(reference_sha256=digest(before), extracted_sha256=digest(after),
                same_except_date=strip_date(lhs) == strip_date(rhs),
                same_except_date_and_version=spef_data(lhs) == normalized,
                normalized_sha256=normalized, nets=len(new),
                changed_capacitances=sum(v != 0 for v in delta.values()),
                largest_absolute_change_pf=abs(delta[worst]), net=worst.decode() if delta[worst] else None)


def strip_date(data):
    return re.sub(rb'^\*DATE "[^"\n]*"\n', b"", data, count=1, flags=re.M)


def readback(out, trial, revision):
    request, _ = timing.authority(trial)
    rows = {}
    for model in RULE_SHA:
        log = out / "results" / (model + ".log")
        text = log.read_text()
        require(text.count("PINWHEEL_EXTRACTION_COMPLETE " + model) == 1
                and not re.search(r"^(?:Error[: ]|\[ERROR)", text, re.M), "Incomplete OpenRCX run")
        original = f"{model}/flow/01-openroad-rcx/nom/{TOP}.nom.spef"
        hashes = {r["input_sha256"]["/work/result/" + original] for r in request["cases"] if r["model"] == model}
        require(len(hashes) == 1, "Inconsistent archive SPEF pins")
        file_record(trial / "timing/run", original, hashes.pop())
        row = compare(trial / "timing/run" / original, out / "results" / (model + ".spef"))
        rows[model] = dict(log_sha256=digest(log), **row)
        if revision == "reference":
            require(row["same_except_date"], "Reference SPEF changed beyond its generation date")
    return rows


def current_probe():
    """OpenSTA now exposes pulse and period checks through report_check_types."""
    tcl = timing.alternate_probe()
    start = tcl.index("    set pulse [sta::min_pulse_width_check_slack")
    end = tcl.index('    puts "PINWHEEL_COVERAGE_SETUP_BEGIN"', start)
    reports = r"""
    foreach check {recovery removal min_pulse_width min_period} {
        set path /tmp/current-$check.rpt
        report_check_types -corner $corner -verbose -digits 6 -$check > $path
        set file [open $path r]
        set result [read $file]
        close $file
        if {$check in {min_pulse_width min_period}} {
            puts "PINWHEEL_ELECTRICAL_APPLICABLE $check [expr {[string trim $result] ne {}}]"
        }
        puts "PINWHEEL_ELECTRICAL_BEGIN $check"
        puts $result
        puts "PINWHEEL_ELECTRICAL_END $check"
    }
"""
    return (tcl[:start] + reports + tcl[end:]).replace(
        "report_pulse_width_checks -corner", "report_check_types -min_pulse_width -max_count 20000 -corner")


def stage_timing(out, extraction, deps, request, models, trial):
    """Select the new LibreLane, Ciel and OpenRCX outputs together for a cross-check."""
    require(models.keys() == RULE_SHA.keys(), "Unexpected extraction models")
    root = out / "inputs"
    root.mkdir(parents=True)
    (out / "results").mkdir()
    cfg = deps / "pdk" / PDK / "libs.tech/librelane/sg13cmos5l_stdcell/config.tcl"
    require(digest(cfg) == timing.CONFIG, "Review PDK parameters")
    sources = {"core.sdc": (ROOT / "physical/streaming-tt.sdc",
                            request["cases"][0]["input_sha256"]["/work/inputs/core.sdc"]),
               "librelane-base.sdc": (deps / "librelane-base.sdc", timing.BASE_SDC),
               "implemented.v": (deps / "views" / (TOP + ".v"), VIEWS[TOP + ".v"])}
    for model, receipt in models.items():
        name = model + ".spef"
        sources[name] = (extraction / "results" / name, receipt["extracted_sha256"])
        archived = trial / "timing/run" / model / "flow/01-openroad-rcx/nom" / (TOP + ".nom.spef")
        sources["archive-" + name] = (archived, receipt["reference_sha256"])
    tasks = []
    for row in request["cases"]:
        libraries = []
        for path in row["env"]["_CURRENT_CORNER_LIBS"].split():
            name = Path(path).name
            entry = (deps / Path(path).relative_to("/work"), IO.get(name, row["input_sha256"][path]))
            require(sources.setdefault(name, entry) == entry, "Inconsistent Liberty inputs")
            libraries.append("/work/" + name)
        for scenario in ("frozen", "stock"):
            env = dict(row["env"], SCRIPTS_DIR=SCRIPTS, CURRENT_NL="/work/implemented.v",
                       _CURRENT_CORNER_LIBS=" ".join(libraries),
                       _SDC_IN="/work/" + timing.SCENARIOS[scenario][0])
            if scenario == "stock":
                env.update(timing.STOCK)
            for prefix in ("", "archive-"):
                spef = "/work/" + prefix + row["model"] + ".spef"
                tasks.append(dict(name=prefix + scenario + "-" + timing.identity(row), probe="alternate.tcl",
                                  env=dict(env, _CURRENT_SPEF_BY_CORNER=spef)))
    require(IO.keys() <= sources.keys() and len(tasks) == 36, "Incomplete current tool matrix")
    # Keep the declared digests that copy_input checked. Rehashing the whole
    # directory here could bless a later mutation as a new worker input.
    inputs = {}
    for name, (source, sha) in sources.items():
        copy_input(source, root / name, sha)
        inputs["/work/" + name] = sha
    (root / "alternate.tcl").write_text(current_probe())
    shutil.copyfile(Path(timing.__file__).with_name("submission_sta_native.py"), root / "worker.py")
    for name in ("alternate.tcl", "worker.py"):
        inputs["/work/" + name] = digest(root / name)
    require({"/work/" + p.name for p in root.iterdir()} == inputs.keys(), "Unexpected timing inputs")
    inputs[SCRIPTS + "/openroad/common/io.tcl"] = "b3bbf8b3804af8b88df81d8f943f4c9375e361476ca650776edc4f4172542e5f"
    inputs[SCRIPTS + "/openroad/common/set_global_connections.tcl"] = (
        "80c6f145ee34a241e089c916656d5586da2c330cdcca5ae7004b1786a1e3b599")
    write(root / "plan.json", dict(inputs=inputs, tasks=tasks, sta_sha256=STA))
    return digest(root / "plan.json")


def compare_slacks(new_log, old_log, mode):
    """Only the SPEF changes between the two runs."""
    new = timing.endpoints(new_log, mode)
    old = timing.endpoints(old_log, mode)
    require(new.keys() == old.keys(), "Timing endpoints changed")
    delta = {pin: new[pin] - old[pin] for pin in new}
    largest = max(delta, key=lambda k: abs(delta[k]))
    return dict(changed=sum(v != 0 for v in delta.values()), max_absolute_change_ns=abs(delta[largest]),
                worst_pin=largest if delta[largest] else None,
                changed_verdicts=sum((new[k] < 0) != (old[k] < 0) for k in new))


def verify_current(out):
    """Reopen all six SPEFs and 36 STA logs without access to the private trial."""
    extraction = read_json(out / "readback.json")
    sta = out / "timing"
    report = read_json(sta / "readback.json")
    require(extraction["schema"] == "pinwheel.submission-extraction.v1"
            and extraction["revision"] == "current"
            and (extraction["image"], extraction["openroad_sha256"]) == VERSIONS["current"]
            and extraction["def_sha256"] == DEF and extraction["target_odb_sha256"] == release.ODB
            and extraction["draft_rules"] == RULE_SHA and extraction["lef"] == LEF
            and extraction["models"].keys() == RULE_SHA.keys() and extraction["qualified_extraction"] is False,
            "Unexpected extraction inputs or claim")
    require(report["schema"] == "pinwheel.current-ttihp27a-timing.v1" and report["sta_sha256"] == STA
            and report["extraction_sha256"] == digest(out / "readback.json")
            and report["scenarios"].keys() == {"frozen", "stock"}, "Unbound current timing result")
    for root, record in ((out, extraction), (sta, report)):
        require(record["target_gds_sha256"] == release.GDS and record["pdk"] == CURRENT.pdk
                and record["image"] == STOCK.image and record["qualified_timing"] is False,
                "Wrong layout, tool or timing claim")
        file_record(root, "inputs/plan.json", record["plan_sha256"])
    for model, row in extraction["models"].items():
        file_record(out / "results", model + ".log", row["log_sha256"])
        file_record(sta / "inputs", model + ".spef", row["extracted_sha256"])
        pair = compare(sta / "inputs" / f"archive-{model}.spef", out / "results" / f"{model}.spef")
        require(row == dict(pair, log_sha256=row["log_sha256"]), "Changed extraction comparison")
    verify_matrix(sta, report["scenarios"])
    return dict(report_sha256=digest(sta / "readback.json"), extraction_sha256=report["extraction_sha256"],
                scenarios={s: {k: v for k, v in r.items() if k != "cases"} for s, r in report["scenarios"].items()})


def verify_matrix(sta, scenarios):
    plan = read_json(sta / "inputs/plan.json")
    tasks = {r["name"] for r in plan["tasks"]}
    require(len(tasks) == len(plan["tasks"]) == 36, "Incomplete current timing matrix")
    for scenario, summary in scenarios.items():
        rows = summary["cases"]
        require(len(rows) == 9, "Expected nine timing corners")
        for case in rows:
            name = scenario + "-" + case["corner"]
            for key, measurement in ((name, case), ("archive-" + name, case["archive_spef"])):
                require(key in tasks and measurement["corner"] == case["corner"], "Unexpected timing corner")
                tasks.remove(key)
                file_record(sta / "results", key + ".log", measurement["log_sha256"])
                require(measurement["hold"]["paths"] == measurement["setup"]["paths"] == 6051,
                        "Missing timing paths")
        for mode in ("setup", "hold"):
            require(summary[mode + "_ns"] == min(r[mode]["worst_ns"] for r in rows)
                    and summary[f"max_{mode}_violations"] == max(r[mode]["violations"] for r in rows),
                    "Current timing extrema changed")
    require(not tasks, "Some timing cases were skipped")


def current_timing(extraction, trial, deps, models):
    out = extraction / "timing"
    request, _ = timing.authority(trial)
    plan = stage_timing(out, extraction, deps, request, models, trial)
    timing.execute(out, (deps / "heavy.lock").resolve(strict=True), image=STOCK.image)
    require(digest(out / "inputs/plan.json") == plan, "Current timing plan changed")
    results = {}
    for scenario in ("frozen", "stock"):
        rows = []
        for row in request["cases"]:
            log = out / "results" / (scenario + "-" + timing.identity(row) + ".log")
            old = log.with_name("archive-" + log.name)
            pair = timing.measure(log, row, request["endpoint_expectations"])
            pair["archive_spef"] = timing.measure(old, row, request["endpoint_expectations"])
            pair["extraction_delta"] = {mode: compare_slacks(log.read_text(), old.read_text(), mode)
                                        for mode in ("min", "max")}
            rows.append(pair)
        results[scenario] = dict(cases=rows, hold_ns=min(r["hold"]["worst_ns"] for r in rows),
                                 setup_ns=min(r["setup"]["worst_ns"] for r in rows),
                                 max_hold_violations=max(r["hold"]["violations"] for r in rows),
                                 max_setup_violations=max(r["setup"]["violations"] for r in rows))
    write(out / "readback.json", dict(schema="pinwheel.current-ttihp27a-timing.v1", scenarios=results,
                                      plan_sha256=plan, image=STOCK.image, sta_sha256=STA, pdk=CURRENT.pdk,
                                      target_gds_sha256=release.GDS, qualified_timing=False,
                                      extraction_sha256=digest(extraction / "readback.json")))
    return results


def replay(out, trial, deps, revision):
    out.mkdir(parents=True, exist_ok=False)
    plan = stage(out, trial, deps, revision)
    image, tool = VERSIONS[revision]
    timing.execute(out, (deps / "heavy.lock").resolve(strict=True), image=image)
    require(digest(out / "inputs/plan.json") == plan, "OpenRCX plan changed")
    rows = readback(out, trial, revision)
    report = dict(schema="pinwheel.submission-extraction.v1", revision=revision, plan_sha256=plan,
                  def_sha256=DEF, target_odb_sha256=release.ODB, target_gds_sha256=release.GDS,
                  pdk=CURRENT.pdk, lef=LEF, draft_rules=RULE_SHA, image=image, openroad_sha256=tool,
                  models=rows, qualified_extraction=False, qualified_timing=False)
    write(out / "readback.json", report)
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("trial", "deps", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    parser.add_argument("--revision", required=True, choices=VERSIONS)
    parser.add_argument("--sta", action="store_true", help="also run the current STA on the new extraction")
    args = parser.parse_args()
    out = args.out.resolve()
    require(out.is_relative_to(ROOT / "build"), "Keep extraction in a fresh build directory")
    require(not args.sta or args.revision == "current", "Use --sta only with the current revision")
    trial, deps = args.trial.resolve(strict=True), args.deps.resolve(strict=True)
    models = replay(out, trial, deps, args.revision)["models"]
    print(models, flush=True)
    if args.sta:
        for name, row in current_timing(out, trial, deps, models).items():
            print(name, {k: v for k, v in row.items() if k != "cases"})
