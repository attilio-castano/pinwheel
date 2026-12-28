"""Recheck the released GDS against the complete archived CDL with the December IHP decks."""
import argparse
import fcntl
import hashlib
import json
from pathlib import Path
import uuid

from streaming_8x4_e982_native import IMAGE
from streaming_8x4_signoff_execute import owned_native
from streaming_8x4_tt_rehearsal import digest, file_record, invalid_constant, json_object, read_json, require
from streaming_tt_signoff import write
from submission_precheck import (
    CURRENT, FROZEN, GUARD, KLAYOUT_TREE, PDK, ROOT, TOP, add_design, check_pdk, release, view_hashes,
)

CDL = "4bde936d6896a26a42ce7c443b3abcb134adc391045edacd5bae80ab42f15c5b"
SCHEMATICS = {FROZEN: CDL, GUARD: "d2c66ab009d8c9b5229c243f70d3f4468ff88c0d2962be5561d5bd018d348991"}
DATABASES = {FROZEN: release.ODB, GUARD: "baf6e76b894ad1ae01b550abbd9962f2da172f1e12087bd75f0c668af66488b2"}
KLAYOUT = "dededb1a3f4156ecc5e8dadb2734c8ee6e6c22f18729cd4c9707b4672deffe7d"
DECKS = {
    "drc/rule_decks/antenna.drc": "85f6d5a6ec9224cd78d3705835006e5741ea5a5d431cda692a96c0ac62437f38",
    "lvs/sg13cmos5l.lvs": "0d91cb6e4c4aba974ffb07175614c183faab1cb8c6b7fab483e38d3cfcb5df5c",
}
# Compare every reference pair and every category, including individual statuses.
RESULTS = {
    "antenna": "20b20ee56065cd925c56e8f8ee4e107142b266ab4aaec3afcb1e71f227aff858",
    "lvs": "c1d5af8b27a54e0f0add1b87de452f87618b075e8f540422ecb2a3c3308ebf72",
}
GUARD_RESULTS = {**RESULTS, "lvs": "6bea6dbd4199090d7507ac20ddd790f23fc362d3b922f0f4783ff7450f9e1bfe"}
WORKER = {
    "scripts/streaming_8x4_signoff_execute.py": "3b897232fb0b56d70a5b2936d75794a4c0064d850a099572023eb25a25f2d043",
    "scripts/streaming_tt_layout.py": "84f8a35f2e2ec9d3ae12ab0d9a27f2ebfee75d9e4310e7011c62dd3dfad4c9d6",
}


def request(design=FROZEN):
    gds = view_hashes(design)[TOP + ".gds"]
    inputs = {"/input/actual.cdl": SCHEMATICS[design], "/input/actual.gds": gds}
    inputs.update({f"/work/pdk/{PDK}/libs.tech/klayout/tech/{k}": v for k, v in DECKS.items()})
    return dict(schema="pinwheel.streaming-8x4-layout-native-request.v1", timeout_each=900,
                source_odb_sha256=DATABASES[design], producer_sha256=WORKER, input_sha256=inputs, qualified=False)


def result(kind, record, design=FROZEN):
    expected = {FROZEN: RESULTS, GUARD: GUARD_RESULTS}[design]
    data = record["result"]
    require(record["kind"] == ("geometry" if kind == "antenna" else "lvs")
            and record["reader_sha256"] == WORKER["scripts/streaming_tt_layout.py"]
            and data["top"] == TOP and data["passed"] is True
            and hashlib.sha256(json.dumps(data, sort_keys=True).encode()).hexdigest() == expected[kind],
            f"Review the {kind} result against the original layout checks")
    return data


def journal(path, native):
    check_journal(path, native, release.ODB)


def check_journal(path, native, source_odb_sha256):
    events = json.loads(path.read_bytes(), object_pairs_hook=json_object, parse_constant=invalid_constant)
    require(native["schema"] == "pinwheel.streaming-8x4-layout-native.v1"
            and native["completed"] is True and native["inputs_unchanged"] is True
            and native["source_odb_sha256"] == source_odb_sha256 and native["qualified"] is False
            and native["physical_acceptance"] is False and type(events) is list and native["events"] == events
            and [e["kind"] for e in events] == ["antenna", "lvs"], "Incomplete native evidence")
    for event, deck, report in zip(events, DECKS, ("antenna.xml", "lvs.lvsdb"), strict=True):
        expected = ["klayout", "-b", "-zz", "-r", f"/work/pdk/{PDK}/libs.tech/klayout/tech/{deck}",
                    "-rd", "input=/input/actual.gds", "-rd", "topcell=" + TOP, "-rd", "run_mode=deep",
                    "-rd", f"report=/work/export/{report}",
                    "-rd", f"log=/work/export/{event['kind']}.native.log"]
        if event["kind"] == "lvs":
            expected += ["-rd", "schematic=/input/actual.cdl", "-rd", "target_netlist=/work/export/lvs.extracted.spice"]
        require(event["executable_sha256"] == KLAYOUT and event["exit_code"] == 0 and event["argv"] == expected,
                "Unexpected native invocation")


def verify(out, design=FROZEN):
    execution, native = (read_json(out / name) for name in ("execution.json", "native-result.json"))
    require(execution["status"] == "completed" and execution["exit_code"] == 0
            and execution["container_termination"]["status"] == "absent" and IMAGE in execution["argv"]
            and read_json(out / "inputs/request.json") == request(design), "Incomplete layout run")
    check_journal(out / "native-journal.json", native, DATABASES[design])
    log = (out / "lvs.native.log").read_text()
    require("Selected NET_ONLY option: false" in log and "Comparison in strict port mode" in log
            and "flag_missing_ports enabled" in log and "Congratulations! Netlists match." in log,
            "Require strict-port transistor LVS")
    observed = {}
    for name, report in (("lvs", "lvs.lvsdb"), ("antenna", "antenna.xml")):
        record = read_json(out / (name + "-result.json"))
        file_record(out, report, record["report_sha256"])
        observed[name] = result(name, record, design)
    files = ["inputs/request.json", "execution.json", "native-journal.json", "native-result.json",
             "lvs.lvsdb", "lvs.extracted.spice", "lvs.native.log", "lvs-result.json",
             "antenna.xml", "antenna.native.log", "antenna-result.json"]
    return dict(schema="pinwheel.submission-layout.v1", pdk=CURRENT.pdk, tree=KLAYOUT_TREE,
                gds=view_hashes(design)[TOP + ".gds"], cdl=SCHEMATICS[design],
                circuit_pairs=len(observed["lvs"]["circuits"]),
                antenna_categories=observed["antenna"]["category_count"],
                files={name: digest(out / name) for name in files}, fabrication_qualified=False)


def run(out, deps, cdl, design=FROZEN, views=None):
    gds = (views or deps / "views") / (TOP + ".gds")
    pdk = deps / "pdk"
    lease = (deps / "heavy.lock").resolve(strict=True)
    file_record(cdl.parent, cdl.name, SCHEMATICS[design])
    file_record(gds.parent, gds.name, view_hashes(design)[gds.name])
    check_pdk(pdk)
    require((pdk / PDK / "SOURCES").read_text().split() == ["IHP-Open-PDK", CURRENT.pdk], "Wrong Ciel PDK")
    for name, sha in WORKER.items():
        file_record(ROOT, name, sha)
    require(out.is_relative_to(ROOT / "build") and not out.exists(), "Choose a fresh directory under build/")
    inputs = out / "inputs"
    inputs.mkdir(parents=True)
    write(inputs / "request.json", request(design))
    owner = str(uuid.uuid4())
    command = ["docker", "run", "--rm", "--pull", "never", "--name", "pinwheel-layout-" + owner[:8],
               "--label", "org.pinwheel.streaming8_owner=" + owner, "--network", "none",
               "--cpus", "1", "--memory", "6g", "--memory-swap", "6g", "--pids-limit", "256",
               "--read-only", "--tmpfs", "/tmp:rw,size=512m", "--cap-drop", "ALL",
               "--security-opt", "no-new-privileges", "--env", "PYTHONDONTWRITEBYTECODE=1",
               "--env", "PYTHONPATH=/worker/scripts"]
    for source, target in ((out, "/work/export"), (inputs, "/work/export/inputs"), (pdk, "/work/pdk"),
                           (ROOT / "scripts", "/worker/scripts"), (ROOT / "physical", "/worker/physical"),
                           (cdl, "/input/actual.cdl"), (gds, "/input/actual.gds")):
        command.extend(["--mount", f"type=bind,source={source},target={target}" + ("" if source == out else ",readonly")])
    command += ["--workdir", "/work/export", "--entrypoint", "python3", IMAGE, "-B",
                "/worker/scripts/streaming_8x4_signoff_execute.py", "native-layout",
                "--request", "/work/export/inputs/request.json"]
    with lease.open("rb") as lock:
        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        require(not (lease.parent / "cleanup-unconfirmed.json").exists(), "Review prior cleanup")
        owned_native(command, out, owner, 2100)
    check_pdk(pdk)
    receipt = verify(out, design)
    write(out / "readback.json", receipt)
    print(receipt)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("out", "deps", "cdl"):
        parser.add_argument("--" + key, required=True, type=Path)
    parser.add_argument("--views", type=Path)
    add_design(parser)
    args = parser.parse_args()
    run(args.out.resolve(), args.deps.resolve(strict=True), args.cdl.resolve(strict=True), args.design,
        args.views.resolve(strict=True) if args.views else None)
