"""Bound projected Metal4 supply injections and compare individual cell loads.

Apply DC current conservation to the set of ideal source nodes under each
projected landing. The exported CSV has magnitudes only. Sum across the
boundary of the set, rounding each term up. This bounds the magnitude
of the net injection in that model, not currents in individual cuts.
"""
import argparse
from decimal import Decimal
import hashlib
import json
import re

import streaming_8x4_hold_cap_ir_readback as ir
from streaming_8x4_hold_cap_via_audit import dbu
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_guard_activity as activity
import submission_guard_contacts as contacts
from submission_guard_geometry import matrix
from submission_guard_power import local, verify as power
from submission_precheck import GUARD, GUARD_VIEWS
from timing_closure import fresh

# CMOS5L §3.5 entries. Neither a modeled cell nor a landing is a single physical cut.
TOPVIA_MA = Decimal("1.4")
CONTACT_MA = Decimal("0.3")


def upper_ma(raw):
    """Raise each normalized nonzero scientific-notation value by half a display unit."""
    require(re.fullmatch(r"(?:[1-9]\.\d{3}e[+-]\d{2,3}|0\.000e\+00)", raw), "Changed current precision")
    amps = Decimal(raw)
    return 1000 * amps + Decimal(5).scaleb(amps.as_tuple().exponent + 2) if amps else Decimal(0)


def assignments(detail, projection, rail):
    r = detail["rails"][rail]
    rects = ir.rail_rectangles(local("views-" + GUARD) / "design.fp3.lef")[rail]
    nodes = {(dbu(x), dbu(y)) for x, y in r["nodes_um"]}
    groups, points = contacts.resolve(contacts.landings(projection, rail), rail, rects, nodes)
    require(set(points) == nodes and len(nodes) == len(r["nodes_um"])
            and hashlib.sha256(json.dumps(groups, sort_keys=True).encode()).hexdigest() == r["assignments_sha256"],
            "Incomplete or different projected supply")
    return {(dbu(x), dbu(y)): i for i, group in enumerate(groups) for x, y in group["source_nodes_um"]}, groups


def crossings(edges, membership, count):
    totals = [Decimal(0)] * count
    cuts = [0] * count
    touched = set()
    for a, b, raw in edges:
        value = upper_ma(raw)
        i, j = membership.get(a), membership.get(b)
        for point, group in ((a, i), (b, j)):
            if group is not None:
                touched.add(point)
                if i != j:
                    totals[group] += value
                    cuts[group] += 1
    require(touched == membership.keys() and all(cuts), "Unobserved source or isolated landing")
    return totals


def currents(path, rail):
    with (path / f"{rail}-current.csv").open() as stream:
        rows = ir.csv_rows(stream, "Node0 Layer,Node0 X location,Node0 Y location,Node1 Layer,Node1 X location,"
                                   "Node1 Y location,Current")
        for la, xa, ya, lb, xb, yb, raw in rows:
            if "Metal4" in (la, lb):
                yield ((dbu(float(xa)), dbu(float(ya))) if la == "Metal4" else None,
                       (dbu(float(xb)), dbu(float(yb))) if lb == "Metal4" else None, raw)


def loads_and_sources(path, rail, instances):
    """All modeled loads are on Metal1. Metal4 BPin terminals are passive leaves."""
    sources, passive, loads, terminals = set(), set(), {}, set()
    expected = {"VPWR": "VDD", "VGND": "VSS"}[rail]
    with (path / f"{rail}.spice").open() as stream:
        for line in stream:
            if line.startswith("V"):
                _, name, ref, dc, volts = line.split()
                kind, layer, x, y = ir.node(name)
                require((kind, layer, ref, dc, float(volts)) == ("Node", "Metal4", "0", "DC", ir.VOLTAGES[rail])
                        and (x, y) not in sources, "Wrong Metal4 source")
                sources.add((x, y))
            elif line.startswith("* Sink for "):
                cell, pin = line.strip().removeprefix("* Sink for ").rsplit("/", 1)
                source, name, ref, dc, amps = next(stream).split()
                require(pin == expected and instances[cell]["terminals"][pin]["net"] == rail
                        and ir.node(name)[:2] == ("ITermNode", "Metal1") and ref == "0" and dc == "DC"
                        and source == "I" + str(len(loads)) and cell not in loads and name not in terminals,
                        "Wrong or repeated cell current")
                terminals.add(name)
                loads[cell] = upper_ma(amps)
            elif line.startswith("R"):
                _, a, b, _ = line.split()
                if "BPinNode_" in line:
                    require(a.startswith("Node_Metal4_") and b == "BPin" + a and b not in passive,
                            "Block pin could carry current")
                    passive.add(b)
                elif "Metal4" in line:
                    require(a.startswith("Node_") and b.startswith("Node_"), "Unscreened Metal4 terminal")
            else:
                require(line.startswith(("*", ".", "\n")), "Unexpected element or missing sink comment")
    require(len(passive) == 105 and len(loads) == 79489, "Wrong native terminal inventory")
    return loads, sources


def audit(row, detail, projection, instances):
    path = local(row["solver"])
    file_record(path, "report.json", row["solver_sha256"])
    request = power(path)["request"]
    require(request["contacts"] == row["contacts"] and request["case"] == row["case"], "Wrong power case")
    loads, rails = {}, {}
    for rail in ir.VOLTAGES:
        loads[rail], sources = loads_and_sources(path, rail, instances)
        require(len(sources) == row["rails"][rail]["sources"], "Wrong source census")
        if row["contacts"] is not None:
            mapping, groups = assignments(detail, projection, rail)
            require(sources == mapping.keys(), "Projected Metal4 sources changed")
            totals = crossings(currents(path, rail), mapping, len(groups))
            peak = totals.index(max(totals))
            rails[rail] = dict(landings=len(groups), nodes=len(mapping), peak_index=peak,
                               peak=groups[peak]["contact"], upper_ma=float(totals[peak]),
                               above_single_via=sum(x > TOPVIA_MA for x in totals))
    require(loads["VPWR"] == loads["VGND"], "Mismatched cell currents")
    cells = loads["VPWR"]
    highest = max(cells, key=cells.get)
    return dict(rails=rails, loads=len(cells), peak_cell=highest, upper_ma=float(cells[highest]),
                above_single_contact=sum(x > CONTACT_MA for x in cells.values()), solver_sha256=row["solver_sha256"])


def report(dc):
    rows = read_json(dc / "report.json")["cases"]
    slot = local(matrix(rows))
    detail = contacts.verify(slot)
    projection = read_json(local(detail["projection"]) / "report.json")
    instances = activity.inventory()["instances"]
    cases = {r["solver"]: audit(r, detail, projection, instances) for r in rows}
    require(len(cases) == 4, "Repeated power case")
    return dict(schema="pinwheel.guard-feeds.v1", design=GUARD, pins=GUARD_VIEWS, process_spec=ir.PROCESS_SPEC,
                current=dc.name, current_sha256=digest(dc / "report.json"), contacts=slot.name,
                slot_sha256=digest(slot / "report.json"), cases=cases, topvia_ma=float(TOPVIA_MA),
                contact_ma=float(CONTACT_MA), ideal=True, qualified=False, per_cut_current=False, transient=False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--current", required=True)
    args = parser.parse_args()
    out = fresh(args.tag)
    result = report(local(args.current))
    write(out / "report.json", result)
    for case, data in result["cases"].items():
        print(case, data["upper_ma"], "mA/peak cell, mA/peak landing", [r["upper_ma"] for r in data["rails"].values()])
