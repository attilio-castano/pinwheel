"""Solve the guard-03 DC grid against observed activity, using an immutable local CAD image.

The block-pin case is an ideal distributed supply. The optional contact
map selects a subset on the same grid. Neither case includes the source
impedance of the parent, a power switch, the package or the board.
"""
import argparse
from pathlib import Path
import re

from streaming_8x4_e982_native import IMAGE
import streaming_8x4_hold_cap_ir as dc
from streaming_8x4_hold_cap_ir_readback import PROCESS_SPEC
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_guard_activity as activity
from submission_layout import DATABASES
from submission_precheck import CURRENT, GUARD, GUARD_VIEWS, PDK, TOP
from timing_closure import BASE, fresh
import timing_views as views

SPEF = "9b3ab9e1cc71a5371b224b642db94f57e0e045b9e35cbaa61796107649ae756f"
SDC = "bcfd5a3ee86ccf13d6a8851e4b8d05b02584926862b922efa00204b3f628d0e5"
LIBS = {views.LIB: views.TYP,
        "sg13cmos5l_io/lib/sg13cmos5l_io_typ_1p2V_3p3V_25C.lib":
            "024eb5be8858aca1416cf7bdccb91b25e5b1951a5ea5b242968047a2bd26d9f3"}
ARTIFACTS = ("inputs/analysis.tcl", "inputs/request.json", "execution.json", "container.log", "metrics.json",
             "power.json", "activity.rpt", "parasitics.rpt",
             *(rail + suffix for rail in dc.VOLTAGES for suffix in ("-voltage.csv", "-current.csv", ".spice")))


def local(tag):
    require(type(tag) is str and re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", tag), "Use a local tag")
    path = BASE / tag
    require(path.resolve(strict=True) == path and path.is_dir(), "Use an existing local timing tag")
    return path


def analysis():
    libs = "\n".join(f"    read_liberty -corner {dc.CORNER} /work/pdk/{PDK}/libs.ref/{name}" for name in LIBS)
    values = dict(CORNER=dc.CORNER, TOP=TOP, LIBRARIES=libs, SHEET_MODEL="", EXTERNAL_OHM="VPWR 0 VGND 0",
                  ACTIVITY=f"read_vcd -scope {'/'.join(activity.SCOPE)} /input/activity.vcd")
    return re.sub(r"@([A-Z_]+)@", lambda m: values[m[1]], dc.TCL)


def inputs(wave, case, contacts=None):
    workload = activity.verify(wave, case)
    view = local("views-" + GUARD)
    file_record(view, "design.gds", GUARD_VIEWS[TOP + ".gds"])
    file_record(view, "design.fp3.lef", GUARD_VIEWS[TOP + ".lef"])
    chip = local(GUARD)
    paths = {"trial.odb": (chip / "route/design.odb", DATABASES[GUARD]),
             "core.sdc": (chip / "timing/inputs/core.sdc", SDC),
             "typ.spef": (chip / "timing/inputs/TYP.spef", SPEF),
             "activity.vcd": (wave / "activity.vcd", workload["files"]["activity.vcd"])}
    if contacts is not None:
        from submission_guard_contacts import verify
        selected = verify(contacts)
        for rail in dc.VOLTAGES:
            name = rail + ".vsrc"
            paths[name] = (contacts / name, selected["files"][name])
    for path, sha in paths.values():
        file_record(path.parent, path.name, sha)
    request = dict(schema="pinwheel.guard-dc.v1", image=IMAGE, openroad=dc.OPENROAD, corner=dc.CORNER,
                   design=GUARD, pins=GUARD_VIEWS, pdk=CURRENT.pdk, liberty=LIBS, spec=PROCESS_SPEC,
                   inputs={name: sha for name, (_, sha) in paths.items()}, clock_period_ns=20,
                   voltages=dc.VOLTAGES, activity=wave.name, case=case, workload_sha256=digest(wave / "report.json"),
                   contacts=contacts.name if contacts else None,
                   projection_sha256=digest(contacts / "report.json") if contacts else None,
                   qualified=False, transient=False, parent_impedance=False)
    return request, [(path, "/input/" + name) for name, (path, _) in paths.items()]


def check_pdk(deps):
    pdk = deps / "pdk" / PDK
    for name, sha in LIBS.items():
        file_record(pdk / "libs.ref", name, sha)
    file_record(pdk, "libs.doc/doc/SG13CMOS5L_os_process_spec.pdf", PROCESS_SPEC["sha256"])


def verify(out):
    request = read_json(out / "inputs/request.json")
    expected, mounts = inputs(local(request["activity"]), request["case"],
                              local(request["contacts"]) if request["contacts"] else None)
    require(request == expected and (out / "inputs/analysis.tcl").read_text() == analysis(),
            "DC inputs changed")
    execution = read_json(out / "execution.json")
    argv = execution["argv"]
    for path, target in mounts:
        require(argv.count(f"type=bind,source={path},target={target},readonly") == 1, "Unexpected DC mount")
    log = (out / "container.log").read_text()
    require(execution["status"] == "completed" and execution["exit_code"] == 0
            and execution["container_termination"]["status"] == "absent"
            and argv[-8:] == ["openroad", IMAGE, "-exit", "-threads", "1", "-metrics",
                              "/work/export/metrics.json", "/work/export/inputs/analysis.tcl"]
            and dc.OPENROAD in log and "[ERROR " not in log
            and all(log.count(f"PINWHEEL_DC_END {r}") == 1 for r in dc.VOLTAGES), "Incomplete DC solve")
    result = read_json(out / "report.json")
    require(result == dict(request=request, files={name: digest(out / name) for name in ARTIFACTS}),
            "DC outputs changed")
    return result


def solve(out, deps, case, wave, contacts):
    check_pdk(deps)
    request, mounts = inputs(wave, case, contacts)
    root = out / "inputs"
    root.mkdir()
    write(root / "request.json", request)
    (root / "analysis.tcl").write_text(analysis())
    views.execute(out, deps, "guard-power", mounts)
    check_pdk(deps)
    write(out / "report.json", dict(request=request, files={name: digest(out / name) for name in ARTIFACTS}))
    verify(out)
    print(out, read_json(out / "power.json")["Total"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--case", choices=activity.TRACE, required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--activity", required=True)
    parser.add_argument("--contacts", help="a checked guard-03 contact projection")
    parser.add_argument("--deps", type=Path, required=True)
    args = parser.parse_args()
    solve(fresh(args.tag), args.deps.resolve(strict=True), args.case, local(args.activity),
          local(args.contacts) if args.contacts else None)
