"""Independently rejoin guard-03 rail exports and account for missing current coverage."""
import argparse
import math
import re

from streaming_8x4_hold_cap_activity import observed_pins
import streaming_8x4_hold_cap_ir_readback as ir
from streaming_8x4_tt_rehearsal import digest, read_json, require
from streaming_tt_signoff import write
import submission_guard_activity as activity
import submission_guard_power as power
from submission_power import differential
from submission_precheck import GUARD, GUARD_VIEWS
from timing_closure import fresh
from timing_measure import annotations


def check_model(out, inventory):
    log = (out / "container.log").read_text()
    metrics = read_json(out / "metrics.json")
    require(metrics["flow__warnings__count"] == metrics["flow__errors__count"] == 0, "Review solver diagnostics")
    annotations((out / "parasitics.rpt").read_text())
    pins, _ = observed_pins(inventory, signal_count=activity.SIGNAL_CELLS)
    expected = {f"{cell}/{pin}" for cell, pin in pins} | inventory["public_bterms"].keys()
    annotation = (out / "activity.rpt").read_text()
    names = re.findall(r"^\s+vcd (\S+)$", annotation, re.M)
    require(len(names) == len(expected) == 131698 and set(names) == expected
            and re.search(r"^unannotated\s+0$", annotation, re.M)
            and annotation.split("Unannotated pins:", 1)[1].strip() == "", "Incomplete VCD annotation")
    cut = {layer: 20.0 for layer, _ in ir.VIA.values()}
    values = re.findall(r"^  (\w+): (\S+) Ohm per (?:square|cut)$", log, re.M)
    for name, expected_value in (ir.SHEET | cut).items():
        require({float(v) for k, v in values if k == name} == {expected_value}, "Incorrect sheet or via model")
    return log, metrics, cut


def rail_data(out, rail, request, inventory, cut, log, metrics, watts):
    body = log.split(f"PINWHEEL_DC_BEGIN {rail}\n", 1)[1].split(f"PINWHEEL_DC_END {rail}\n", 1)[0]
    errors = out / f"{rail}-errors.rpt"
    require(not errors.exists() or errors.stat().st_size == 0, "Disconnected power geometry")
    groups, excluded, sources, loads = ir.electrical_edges(out, rail, ir.SHEET, cut)
    require(loads and math.isclose(math.fsum(loads), watts / ir.VOLTAGES["VPWR"], rel_tol=5e-4),
            "Exported rail loads disagree with total power")
    rectangles = ir.rail_rectangles(power.local("views-" + GUARD) / "design.fp3.lef")[rail]
    requested, expected = None, None
    if request["contacts"]:
        path = power.local(request["contacts"])
        requested = {"path": str(path / f"{rail}.vsrc")}
        expected = read_json(path / "report.json")["rails"][rail]["nodes_um"]
    census = ir.check_sources(rail, sources, requested, rectangles, expected)
    require(set(map(int, re.findall(r"^Source nodes: (\d+)$", body, re.M))) == {census["count"]},
            "Native source count mismatch")
    pins = {(name, pin) for name, cell in inventory["instances"].items()
            for pin, row in cell["terminals"].items() if row["net"] == rail}
    volts = ir.instance_voltages(out, rail, pins, instances=100853)
    drop = metrics[f"design_powergrid__drop__worst__net:{rail}__corner:{ir.CORNER}"]
    current = metrics[f"design_powergrid__current__max__net:{rail}__corner:{ir.CORNER}"]
    require(math.isfinite(drop) and 0 < drop < ir.VOLTAGES["VPWR"] and
            math.isclose(current * 1000, max(g["max_current"]["current_ma"] for g in groups.values()),
                         rel_tol=5e-4), "Inconsistent native electrical extrema")
    return volts, dict(segments=groups, terminals=len(pins), excluded_terminal_edges=excluded,
                       sources=census["count"], loads=len(loads), load_ma=1000 * math.fsum(loads),
                       max_current_ma=1000 * current, drop_mv=1000 * drop)


def analyze(out):
    request = power.verify(out)["request"]
    inventory = activity.inventory()
    log, metrics, cut = check_model(out, inventory)
    watts = read_json(out / "power.json")["Total"]
    require(watts["total"] > 0 and math.isclose(watts["total"], sum(watts[k] for k in
            ("switching", "internal", "leakage")), rel_tol=5e-6), "Invalid power components")
    rails, volts = {}, {}
    for rail in ir.VOLTAGES:
        volts[rail], rails[rail] = rail_data(out, rail, request, inventory, cut, log, metrics, watts["total"])
    worst, minimum = differential(volts)
    segments = {f"{rail}/{layer}": group for rail, data in rails.items() for layer, group in data["segments"].items()}
    ratio, segment = max((g["max_utilization"]["ratio"], k) for k, g in segments.items() if g["max_utilization"])
    return dict(case=request["case"], contacts=request["contacts"], solver=out.name,
                solver_sha256=digest(out / "report.json"), power_w=watts, rails=rails,
                drop_mv=(ir.VOLTAGES["VPWR"] - minimum) * 1000, minimum_v=minimum, worst_cell=worst,
                peak_ratio=ratio, peak_layer=segment, vcd_annotated=131698,
                edges=sum(g["edges"] for g in segments.values()),
                over_limit=sum(g["over_limit"] for g in segments.values()),
                outside_table=sum(g["outside_table"] for g in segments.values()))


def report(names):
    rows = [analyze(power.local(name)) for name in names]
    require(rows and len(rows) == len({(r["case"], r["contacts"]) for r in rows}), "Missing or repeated DC case")
    return dict(schema="pinwheel.guard-current.v1", design=GUARD, pins=GUARD_VIEWS, cases=rows,
                process_spec=ir.PROCESS_SPEC, qualified_ir_drop=False, qualified_em=False,
                transient_droop_analyzed=False, terminal_current_qualified=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("solves", nargs="+")
    args = parser.parse_args()
    destination = fresh(args.tag)
    result = report(args.solves)
    write(destination / "report.json", result)
    for row in result["cases"]:
        print(row["solver"], row["power_w"]["total"] * 1000, "mW", row["drop_mv"], "mV worst cell",
              row["peak_layer"], row["peak_ratio"], "peak fraction", row["over_limit"], "above",
              row["outside_table"], "outside table")
