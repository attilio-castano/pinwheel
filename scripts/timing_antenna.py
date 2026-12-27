"""Target local CMOS5L protection at the gate whose metal area check failed."""
from collections import defaultdict
import re

from streaming_8x4_e982_native import require

MASTER = "sg13cmos5l_antennanp"


def violations(text, count):
    """Read the failing pin and layer, not every load on the affected net."""
    hits = defaultdict(list)
    net, pin, layer = None, None, None
    seen = set()
    for line in text.splitlines():
        if line.startswith("Net: "):
            net = line.split()[1]
            require(net not in seen, "Repeated antenna net")
            seen.add(net)
            pin, layer = None, None
        elif line.startswith("  Pin:"):
            pin = line.split()[1]
            layer = None
        elif line.startswith("    Layer:"):
            layer = line.split()[1]
        elif "(VIOLATED)" in line:
            require(net and pin and pin.count("/") == 1 and layer and "Required ratio:" in line,
                    "Malformed antenna report")
            hits[net].append((pin, layer))
    require(hits.keys() == seen and len(seen) == count, "Missing antenna details")
    return dict(hits)


def plan(hits, edits):
    """One diode per newly flagged input on these low-fanout signal branches."""
    previous = edits.get("diodes", [])
    sinks = {}
    for row in [*edits["edits"], *edits.get("pads", []), *edits.get("leaves", []), *edits.get("mixed", [])]:
        sinks[row["source"]] = row["instance"] + "/A"
        sinks[row["branch"]] = row["pin"]
    result = []
    for net, targets in sorted(hits.items()):
        for pin in sorted({p for p, _ in targets}):
            require(sinks.get(net) == pin and all(p["net"] != net for p in previous),
                    "Expected an unprotected data repair")
            require(re.fullmatch(r"[\w.\[\]]+", net) and not net.startswith(("clk", "ui_in[", "uio_in[")),
                    "Protected net")
            result.append(dict(net=net, pin=pin, instance=f"pw_ant_{len(previous) + len(result)}"))
    return result


def verify(edits, requested):
    rows = edits.get("diodes", [])
    require(len(requested) == len(rows), "Wrong protection count")
    for i, (cell, wanted) in enumerate(zip(rows, requested, strict=True)):
        meta = {k: cell[k] for k in ("instance", "pin", "net")}
        require(meta == wanted and cell["kind"] == "antennanp" and cell["instance"] == f"pw_ant_{i}"
                and 0 <= cell["distance_nm"] <= 100000, "Wrong diode, location or pin")


def apply(block, db, changes, sites, place, pin_xy, dirty):
    master = db.findMaster(MASTER)
    require(master.getWidth() == 3 * 480, "Bad diode width")
    result = []
    for row in changes:
        inst, name = row["pin"].split("/")
        load = block.findInst(inst).findITerm(name)
        net = load.getNet()
        require(str(load.getIoType()) == "INPUT" and name not in ("RESET_B", "CLK")
                and net.getName() == row["net"] and not list(net.getBTerms())
                and str(net.getSigType()) == "SIGNAL" and not net.isSpecial()
                and len(list(net.getITerms())) == 2, "Unexpected diode target or fanout")
        x, y, orient, cost = sites.take(pin_xy(load), master.getWidth())
        require(cost <= 100000, "Distant protection site")
        protection = place(master, row["instance"], x, y, orient)
        protection.findITerm("A").connect(net)
        result.append(dict(row, kind="antennanp", x=x, y=y, orient=orient, distance_nm=cost))
        dirty.add(row["net"])
    return result
