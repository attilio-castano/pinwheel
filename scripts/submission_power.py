"""Recompute the frozen 8×4 DC and current screens from exported solver data.

This is a readback of twelve retained nominal and stress cases. No new
rail solve, package model or process qualification is implied.
"""
import argparse
import math
from pathlib import Path

import streaming_8x4_hold_cap_ir_readback as ir
from streaming_8x4_tt_rehearsal import file_record, read_json, require
from streaming_tt_signoff import write
from submission_precheck import ROOT, release

REPORTS = {
    "ir-em-readback.json": "d1bb974807b3caf1e1daa85cbddd314e06dede45980074f6d8c932d03c8de7e9",
    "goal-workload-readback-01.json": "583e147c2d7cbad0f1d9d2f137b6029286058b5d861a944c88a648e97c4c6a68",
    "goal-i2c-asymmetric-readback-01.json": "24a444bf858c26740bfd07ae475aee70a7854b13926acb20a2711934ecb3ac4d",
}
INVENTORY = "d1a6e5fb7f084cc186a4d213e377bcb48869a036f503bfd136859de9baa50fa2"


def checked(root, name, sha):
    file_record(root, name, sha)
    return read_json(root / name)


def terminals(trial):
    inventory = checked(trial, "views/actual-signal/inventory.json", INVENTORY)
    return {rail: {(name, pin) for name, inst in inventory["instances"].items()
                   for pin, term in inst["terminals"].items() if term["net"] == rail} for rail in ir.VOLTAGES}


def differential(volts):
    power, ground = volts["VPWR"], volts["VGND"]
    require(power and power.keys() == ground.keys(), "Supply and return cells differ")
    cell = min(power, key=lambda name: power[name] - ground[name])
    return cell, power[cell] - ground[cell]


def analyze(directory, case, pins):
    folder = directory / case["case"]
    request = checked(folder, "request.json", case["request"]["sha256"])
    native = checked(folder, "readback.json", case["native"]["sha256"])
    require(request["inputs"]["/input/trial.odb"]["sha256"] == release.ODB
            and request["target_gds_sha256"] == release.GDS and request["rail_voltages_v"] == ir.VOLTAGES
            and request["clock_period_ns"] == 20 and request["corner"] == ir.CORNER
            and native["status"] == "completed" and native["request"] == case["request"],
            "Unexpected electrical inputs")
    bindings = {Path(row["path"]).name: row["sha256"] for row in native["artifacts"]}
    require(len(bindings) == len(native["artifacts"]), "Ambiguous artifact binding")
    power = checked(folder, "power.json", bindings["power.json"])["Total"]
    metrics = checked(folder, "metrics.json", bindings["metrics.json"])
    require(power == case["power_w"] and power["total"] > 0, "Wrong power model")
    sheet = {k: v * request.get("sheet_resistance_scale", {}).get(k, 1) for k, v in ir.SHEET.items()}
    cut = {name: 20.0 for name, _ in ir.VIA.values()}
    volts, segments = {}, {}
    for rail, expected in case["rails"].items():
        for suffix in (".spice", "-current.csv", "-voltage.csv"):
            file_record(folder, rail + suffix, bindings[rail + suffix])
        groups, excluded, sources, loads = ir.electrical_edges(folder, rail, sheet, cut)
        require(groups == expected["segments"] and excluded == expected["excluded_terminal_edges"]
                and len(sources) == expected["source"]["count"] and len(loads) == expected["exported_loads"]
                and math.isclose(math.fsum(loads), power["total"] / ir.VOLTAGES["VPWR"], rel_tol=5e-4),
                "Electrical edge, contact or load mismatch")
        volts[rail] = ir.instance_voltages(folder, rail, pins[rail])
        drop = metrics[f"design_powergrid__drop__worst__net:{rail}__corner:{ir.CORNER}"] * 1000
        require(drop == expected["worst_drop_mv"], "Different solver drop metric")
        segments.update({f"{rail}/{layer}": group for layer, group in groups.items()})
    cell, minimum = differential(volts)
    require(minimum == case["minimum_instance_differential_v"] and cell == case["worst_instance"],
            "Different cell-local worst drop")
    ratio, segment = max((g["max_utilization"]["ratio"], k) for k, g in segments.items() if g["max_utilization"])
    return dict(case=case["case"], power_mw=power["total"] * 1000, cells=len(volts["VPWR"]),
                worst_cell=cell, drop_mv=(ir.VOLTAGES["VPWR"] - minimum) * 1000,
                sheet_c=case["sheet_temperature_c"], peak_ratio=ratio, peak_layer=segment,
                edges=sum(g["edges"] for g in segments.values()),
                over_limit=sum(g["over_limit"] for g in segments.values()),
                outside_table=sum(g["outside_table"] for g in segments.values()))


def replay(trial, out):
    out.mkdir(parents=True, exist_ok=False)
    pins = terminals(trial)
    cases = []
    folder = trial / "power-dc"
    for name, expected in REPORTS.items():
        report = checked(folder, name, expected)
        require(report["inventory"]["sha256"] == INVENTORY and report["target_gds_sha256"] == release.GDS
                and report["target_odb_sha256"] == release.ODB and report["status"] == "diagnostic"
                and report["process_spec"] == ir.PROCESS_SPEC, "Wrong candidate or current limits")
        for case in report["cases"]:
            cases.append(analyze(folder, case, pins))
            print(case["case"], cases[-1]["drop_mv"], "mV", flush=True)
            write(out / "progress.json", cases)
    require(len(cases) == len({c["case"] for c in cases}) == 12, "Incomplete DC workload inventory")
    result = dict(schema="pinwheel.submission-power.v1", reports=REPORTS, target_gds_sha256=release.GDS,
                  cases=cases, max_drop_mv=max(r["drop_mv"] for r in cases),
                  peak_ratio=max(r["peak_ratio"] for r in cases), solver_rerun=False,
                  transient_droop_analyzed=False, qualified_ir_drop=False, qualified_em=False)
    write(out / "readback.json", result)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("trial", "out"):
        parser.add_argument("--" + key, type=Path, required=True)
    args = parser.parse_args()
    out = args.out.resolve()
    require(out.is_relative_to(ROOT / "build"), "Use a fresh build directory")
    replay(args.trial.resolve(strict=True), out)


if __name__ == "__main__":
    main()
