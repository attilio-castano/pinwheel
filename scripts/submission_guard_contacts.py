"""Translate run 98's projected TopVia1 landings to exact guard-03 grid nodes.

A contact is a finite Metal4 rectangle. Select every network node inside
it under the mirrored placement and require OpenROAD to export that set.
This is a local placement hypothesis, with ideal voltage at each node.
"""
import argparse
import hashlib
import json

from streaming_8x4_hold_cap_ir_readback import DBU, VOLTAGES, node, rail_rectangles
from streaming_8x4_hold_cap_parent_power import resolve, source_csv
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_guard_power import local, verify as check_power
from submission_parent import SOURCES, TRACE
from submission_parent_power import ARCHIVES
from submission_precheck import GUARD, GUARD_VIEWS, TOP
from timing_closure import fresh


def check_projection(parent, folder):
    placement = read_json(parent / "report.json")
    geometry = read_json(parent / "geometry.json")
    require(placement["schema"] == "pinwheel.local-parent.v2" and placement["design"] == GUARD
            and placement["pins"] == GUARD_VIEWS and placement["sources"] == {k: list(v) for k, v in SOURCES.items()}
            and placement["allocated"] is False and placement["hosted"] is False
            and placement["wrapper"]["result"]["trace"]["sha256"] == TRACE
            and placement["wrapper"]["pins"] == 43 and placement["geometry"] == digest(parent / "geometry.json")
            and geometry["comparison"]["geometry_tolerance_dbu"] == 0, "Unexpected parent evidence")
    for name, sha in GUARD_VIEWS.items():
        file_record(parent / "preview/tt_submission", name, sha)
        require(geometry["preview"]["sha256"]["tt_submission/" + name] == sha, "Different parent preview")
    file_record(parent, "selected.bin", TRACE)
    file_record(parent, "packed.json", placement["wrapper"]["packed"])
    data = read_json(folder / "report.json")
    require(data["schema"] == "pinwheel.parent-power-projection.v2" and data["design"] == GUARD
            and data["pins"] == GUARD_VIEWS and data["parent"] == digest(parent / "report.json")
            and data["fixed"] == placement["fixed"] and data["shifted_strap_overlap"] is True
            and data["archives"] == {k: list(v) for k, v in ARCHIVES.items()}
            and len(data["control"]) == 48 and sum(data["observed"].values()) == 1590
            and data["projected"]["VPWR"] == 280 and data["projected"]["VGND"] == 315
            and data["projected_cuts"]["VPWR"] == 17360 and data["projected_cuts"]["VGND"] == 8190
            and all(data[k] is False for k in ("routed", "allocated", "qualified")), "Wrong slot projection")
    return data


def landings(data, rail):
    fixed = data["fixed"]
    x0, y0, width, height = fixed["leaf_nm"]
    require(fixed["orientation"] == "FS" and [x0, y0, width, height] == [707520, 3462480, 1724160, 710640],
            "Review the placement transform")
    contacts = []
    for x, y, name in data["contacts"][rail]:
        left, bottom, right, top = data["leaf_metal4_landings_nm"][name]
        require(left == -right and bottom == -top and right > 0 and top > 0, "Asymmetric contact")
        contacts.append(dict(rail=rail, layer="Metal4", x_um=(x - x0) / DBU, y_um=(height - (y - y0)) / DBU,
                             width_um=2 * right / DBU, height_um=2 * top / DBU))
    require(len(contacts) == data["projected"][rail], "Truncated contact map")
    return contacts


def nodes(solve, rail):
    source, resistive = set(), set()
    with (solve / f"{rail}.spice").open() as stream:
        for line in stream:
            if line.startswith("V"):
                _, name, reference, dc, voltage = line.split()
                kind, layer, x, y = node(name)
                require((kind, layer, reference, dc, float(voltage)) == ("Node", "Metal4", "0", "DC", VOLTAGES[rail])
                        and (x, y) not in source, "Unexpected grid source")
                source.add((x, y))
            elif line.startswith("R"):
                for name in line.split()[1:3]:
                    if name.startswith("Node_Metal4_"):
                        resistive.add(node(name)[2:])
    require(source == resistive and len(source) == 5215, "Incomplete distributed grid")
    return source


def build(parent, projection, solve):
    require(check_power(solve)["request"]["contacts"] is None, "Need the distributed solve")
    data = check_projection(parent, projection)
    lef = local("views-" + GUARD) / "design.fp3.lef"
    file_record(lef.parent, lef.name, GUARD_VIEWS[TOP + ".lef"])
    rectangles = rail_rectangles(lef)
    files, rails = {}, {}
    for rail, voltage in VOLTAGES.items():
        assignments, points = resolve(landings(data, rail), rail, rectangles[rail], nodes(solve, rail))
        require(len(points) == {"VPWR": 1470, "VGND": 770}[rail], "Review the projected source census")
        files[rail + ".vsrc"] = source_csv(points, voltage)
        rails[rail] = dict(contacts=len(assignments), nodes_um=[[x / DBU, y / DBU] for x, y in points],
                           assignments_sha256=hashlib.sha256(json.dumps(assignments, sort_keys=True).encode()).hexdigest())
    receipts = {s.name: digest(s / "report.json") for s in (parent, projection, solve)}
    return dict(schema="pinwheel.guard-contacts.v1", design=GUARD, pins=GUARD_VIEWS, parent=parent.name,
                projection=projection.name, solve=solve.name, inputs=receipts, rails=rails,
                files={name: hashlib.sha256(text.encode()).hexdigest() for name, text in files.items()},
                ideal=True, allocated=False, routed=False, qualified=False), files


def verify(out):
    actual = read_json(out / "report.json")
    # Never recursively accept a projected solve as a grid source.
    solve = local(actual["solve"])
    require(read_json(solve / "inputs/request.json")["contacts"] is None, "Expected distributed grid")
    expected, _ = build(local(actual["parent"]), local(actual["projection"]), solve)
    require(actual == expected, "Contact resolution changed")
    for name, sha in expected["files"].items():
        file_record(out, name, sha)
    return actual


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for option in ("parent", "projection", "solve", "tag"):
        parser.add_argument("--" + option, required=True)
    args = parser.parse_args()
    dest = fresh(args.tag)
    result, text = build(local(args.parent), local(args.projection), local(args.solve))
    for name, content in text.items():
        (dest / name).write_text(content)
    write(dest / "report.json", result)
    verify(dest)
    for rail, values in result["rails"].items():
        print(rail, values["contacts"], "contacts", len(values["nodes_um"]), "ideal nodes")
