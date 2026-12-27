"""Use four private reset footprints for the distance-limited NOR bank.

Each chain starts where a new buffer goes. Shift its occupants forward
one position and let the last dedicated tie share an existing high tree.
Do not move registers, clock cells, or any of the earlier delay cells.
"""
from streaming_8x4_e982_native import require

PREFIX = "sg13cmos5l_"
WIDTH = 1920
BANK = {
    "engine.frontend._1086_/D": (("engine.frontend._1057__10580",), "engine.frontend._0281__9804"),
    "engine.frontend._1100_/D": (("engine.frontend._1103__10626",), "engine.core._4546__9102"),
    "engine.frontend._1104_/D": (("fanout3544", "engine.core._3546__8102", "engine.core._1829__6385"),
                                 "engine.core._0422__4978"),
    "engine.frontend._1105_/D": (("engine.core._3903__8459", "engine.core._1756__6312"),
                                 "engine.core._1062__5618"),
}
SLOTS = {
    "engine.frontend._1057__10580": (342240, 238140, "R0"),
    "engine.frontend._1103__10626": (560160, 215460, "R0"),
    "fanout3544": (614880, 207900, "R0"),
    "engine.core._3546__8102": (614880, 219240, "MX"),
    "engine.core._1829__6385": (581280, 196560, "MX"),
    "engine.core._3903__8459": (619680, 192780, "R0"),
    "engine.core._1756__6312": (588000, 192780, "R0"),
}
SHIFT = {a: b for chain, _ in BANK.values() for a, b in zip(chain, chain[1:])}
TYPES = {p: "buf_bus8" if p.endswith(("_1104_/D", "_1105_/D")) else "buf_bus30" for p in BANK}


def master(name):
    return PREFIX + ("buf_1" if name == "fanout3544" else "tiehi")


def move(pin):
    chain, kept = BANK[pin]
    tie = chain[-1]

    def reset(name):
        cell, suffix = name.split("__")
        return cell + "_/D", "net" + suffix

    source, old = reset(tie)
    target, new = reset(kept)
    return dict(pin=source, tie=tie, removed=old, donor=target, kept=kept, net=new)


def verify(edits, enabled):
    require(edits.get("bank_sites", False) is enabled, "Changed bank placement request")
    if not enabled:
        return
    rows = {r["pin"]: r for r in edits["mixed"]}
    require(len(edits["moves"]) >= len(BANK), "Missing reset changes")
    for pin, row in zip(BANK, edits["moves"][-len(BANK):], strict=True):
        require(0 <= row["distance_nm"] <= 35000 and row == dict(move(pin), distance_nm=row["distance_nm"]),
                "Unexpected reset sharing at bank")
        r = rows[pin]
        require(r["kind"] == "buf_1" and (r["x"], r["y"], r["orient"]) == SLOTS[BANK[pin][0][0]],
                "Different bank location")


def reset_distance(source, receiver):
    x, y = source
    tx, ty = receiver
    return abs(x + WIDTH // 2 - tx) + abs(y + 1890 - ty)


def apply(block, edits, cells, pin_xy, dirty):
    import odb

    require(not edits.get("bank_sites") and all(cells.get(p) == k for p, k in TYPES.items()),
            "Expected four matched bus repairs")
    for name, (x, y, orient) in SLOTS.items():
        inst = block.findInst(name)
        require(inst.getMaster().getName() == master(name) and inst.getMaster().getWidth() == WIDTH
                and tuple(inst.getLocation()) == (x, y) and str(inst.getOrient()) == orient,
                "Unexpected occupied bank site")
    locations = {}
    for pin, (chain, kept) in BANK.items():
        record = move(pin)
        source, donor = block.findNet(record["removed"]), block.findNet(record["net"])
        sink = block.findInst(record["pin"][:-2]).findITerm("RESET_B")
        last, live = block.findInst(chain[-1]), block.findInst(kept)
        require(sink.getNet().getName() == last.findITerm("L_HI").getNet().getName() == record["removed"]
                and len(list(source.getITerms())) == 2 and live.getMaster().getName() == PREFIX + "tiehi"
                and live.findITerm("L_HI").getNet().getName() == record["net"] and len(list(donor.getITerms())) <= 7
                and all(not list(n.getBTerms()) and not n.isSpecial() and str(n.getSigType()) == "SIGNAL"
                        for n in (source, donor)), "Expected private high reset and available high tree")
        distance = reset_distance(live.getLocation(), pin_xy(sink))
        require(distance <= 35000, "Reset donor too far away")
        sink.connect(donor)
        dirty.add(record["net"])
        odb.dbInst.destroy(last)
        require(not list(source.getITerms()), "Lost reset load")
        odb.dbNet.destroy(source)
        edits["moves"].append(dict(record, distance_nm=distance))
        for name in reversed(chain[:-1]):
            gate = block.findInst(name)
            nets = [it.getNet() for it in gate.getITerms() if it.getMTerm().getName() not in ("VDD", "VSS")]
            require(nets and all(n and not list(n.getBTerms()) and not n.isSpecial()
                                 and str(n.getSigType()) == "SIGNAL" for n in nets), "Protected pin")
            dirty.update(n.getName() for n in nets)
            x, y, orient = SLOTS[SHIFT[name]]
            gate.setOrient(orient)
            gate.setLocation(x, y)
            if master(name) == PREFIX + "tiehi":
                wire, = nets
                for load in wire.getITerms():
                    if load.getInst().getName() != name:
                        require(load.getMTerm().getName() == "RESET_B"
                                and reset_distance((x, y), pin_xy(load)) <= 165000, "Long reset after relocation")
        x, y, orient = SLOTS[chain[0]]
        tx, ty = pin_xy(block.findInst(pin[:-2]).findITerm("D"))
        locations[pin] = x, y, orient, abs(x + WIDTH // 2 - tx) + abs(y + 1890 - ty)
    edits["bank_sites"] = True
    return locations
