"""Read guard-03 metal corridors and via arrays against the four observed DC cases.

Reuse the numerical and drawing readers from the frozen study. Keep the
geometric width certificate independent of the solver's electrical width.
No contact or via sharing law is assumed in the whole-array comparison.
"""
import argparse
import importlib.metadata
import json
import math

from streaming_8x4_hold_cap_ir_readback import PROCESS_SPEC, SHEET
import streaming_8x4_hold_cap_via_audit as vias
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_guard_current as current
from submission_guard_power import local
from submission_precheck import GUARD, GUARD_VIEWS, TOP
from timing_closure import fresh

DEF = "20de5b3c0da69935a561ab8d58ff38e79feaf74793c6b133551a895ed8ee10b9"


def matrix(rows):
    """The same two observed workloads must be used with both supply models."""
    require(len(rows) == 4 and {r["case"] for r in rows} == {"demo", "reset-upload"}, "Incomplete DC workloads")
    projected = {r["contacts"] for r in rows if r["contacts"] is not None}
    require(len(projected) == 1, "Require one projected slot")
    for case in ("demo", "reset-upload"):
        pair = [r for r in rows if r["case"] == case]
        require(len(pair) == 2 and {r["contacts"] for r in pair} == {None, *projected}
                and pair[0]["power_w"] == pair[1]["power_w"], "Inconsistent supply pair")
    for r in rows:
        require(r["outside_table"] == sum(v["segments"]["Metal1"]["outside_table"] for v in r["rails"].values())
                and r["edges"] == 719961 and r["outside_table"] == 92291, "Review width census")
    return next(iter(projected))


def check_vias(gds, definition, cases):
    families, arrays = vias.parse_def(definition)
    version = vias.gds_arrays(gds, families, arrays)
    results = {}
    for row in cases:
        case = row["solver"]
        results[case] = {}
        for rail in vias.RAILS:
            groups, sensitive = vias.via_currents(local(case), rail, families, arrays)
            require(not sensitive, "Current rounding can change a via verdict")
            for cut, group in groups.items():
                ref = row["rails"][rail]["segments"][cut]
                require(group["arrays"] == ref["edges"] and math.isclose(float(group["maximum"]["array_current_ma"]),
                        ref["max_current"]["current_ma"], rel_tol=1e-10), "Via census or current differs")
            results[case][rail] = groups
    groups = [g for rails in results.values() for layers in rails.values() for g in layers.values()]
    return dict(arrays=sum(map(len, arrays.values())), gdstk=version,
                cuts=sum(len(points) * families[name]["cuts"] for (_, name), points in arrays.items()),
                peak_array_upper_ma=float(max(g["maximum"]["current_upper_rounding_ma"] for g in groups)),
                arrays_needing_sharing=sum(g["arrays_without_one_cut_total_bound"] for g in groups),
                equal_share_failures=sum(g["arrays_over_equal_share_limit"] for g in groups),
                limit_ma=float(vias.LIMIT_MA), cases=json.loads(json.dumps(results, default=float)))


def check_metal(gds, definition, cases, output):
    import klayout.db as db
    import streaming_8x4_hold_cap_metal1_trace as m1

    layout = db.Layout()
    layout.read(str(gds))
    top, = layout.top_cells()
    layer = layout.find_layer(8, 0)
    require(importlib.metadata.version("klayout") == "0.30.8" and layer is not None
            and layout.dbu == 0.001 and top.name == TOP, "Wrong layout, reader or units")
    rails = m1.rail_rows(definition.read_text(), db.Region(top.shapes(layer)).merged())
    result = {}
    for rail, rows in sorted(rails.items()):
        centers = sorted(rows)
        paths = {}
        peak = {}
        for index, case in enumerate(cases):
            seen = set()
            highest = {}
            for points, sample in m1.narrow_edges(local(case["solver"]), rail, SHEET["Metal1"]):
                require(points not in seen, "Duplicate narrow edge")
                seen.add(points)
                if index == 0:
                    state, path = m1.classify(top, layer, points, centers, rows)
                    require(state == "same_rail_corridor" and path and path["certified_min_width_dbu"] >= 160,
                            f"Review {rail} {points} {state}")
                    paths[points] = sample["psm_width_dbu"], path["certified_min_width_dbu"]
                    output.write(json.dumps([rail, points, *paths[points], path["rectangles_dbu"]]) + "\n")
                width, drawing = paths[points]
                require(sample["psm_width_dbu"] == width, "Different modeled width")
                if not highest or sample["current_ma"] > highest["current_ma"]:
                    highest = dict(sample, endpoints_dbu=points, drawing_width_dbu=drawing)
            ref = case["rails"][rail]["segments"]["Metal1"]
            require(seen == paths.keys() and len(seen) == ref["outside_table"]
                    and highest["current_ma"] == ref["max_outside_table"]["current_ma"], "Missing narrow edges")
            peak[case["solver"]] = highest
        result[rail] = dict(rows=len(rows), edges=len(paths), minimum_drawing_nm=min(d for _, d in paths.values()),
                            peak=peak)
        print(rail, len(paths), "narrow edges with paths", flush=True)
    return result


def analyze(out, dc):
    view = local("views-" + GUARD)
    gds, definition = view / "design.gds", view / "design.def"
    checked = read_json(dc / "report.json")
    rows = checked["cases"]
    slot = matrix(rows)
    file_record(view, gds.name, GUARD_VIEWS[TOP + ".gds"])
    file_record(view, definition.name, DEF)
    require(current.report([r["solver"] for r in rows]) == checked, "DC readback mismatch")
    print("Recomputed the four electrical screens", flush=True)
    via_data = check_vias(gds, definition, rows)
    print("Via array total", via_data["arrays"], "upper peak mA", via_data["peak_array_upper_ma"], flush=True)
    write(out / "arrays.json", via_data)
    paths = out / "metal1.jsonl"
    with paths.open("x") as stream:
        metal = check_metal(gds, definition, rows, stream)
    for row in rows:
        file_record(local(row["solver"]), "report.json", row["solver_sha256"])
    file_record(view, gds.name, GUARD_VIEWS[TOP + ".gds"])
    file_record(view, definition.name, DEF)
    require(read_json(dc / "report.json") == checked, "DC report changed")
    result = dict(schema="pinwheel.guard-rail-geometry.v1", design=GUARD, pins=GUARD_VIEWS, def_sha256=DEF,
                  current=dc.name, current_sha256=digest(dc / "report.json"), contacts=slot, process_spec=PROCESS_SPEC,
                  metal=metal, vias={k: v for k, v in via_data.items() if k != "cases"},
                  files={p: digest(out / p) for p in ("arrays.json", paths.name)}, qualified=False,
                  current_density_solved=False, per_cut_solution=False, transient=False)
    write(out / "report.json", result)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--current", required=True)
    args = parser.parse_args()
    analyze(fresh(args.tag), local(args.current))
