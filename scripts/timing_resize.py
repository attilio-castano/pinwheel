"""Exchange two single-strength signal buffers for double-strength cells.

Each replacement must fit the old cell plus the single ordinary filler
immediately to its left. The independently decoded DEF must confirm
the same footprints and the full gate netlist must keep all terminals.
"""
from streaming_8x4_e982_native import require

SITE = 480
PREFIX = "sg13cmos5l_"
NETS = {"fanout1114": ("engine.core._0144_.Y", "net1114"), "fanout27": ("net28", "net27")}


def verify(edits, requested):
    rows = edits.get("resized", [])
    expected = list(NETS) if requested else []
    require(requested == [r["instance"] for r in rows] == expected
            and len({r["filler"] for r in rows}) == len(expected), "Unexpected resized buffer list")
    for r in rows:
        require(set(r) == {"instance", "x", "y", "filler"} and r["filler"] in edits["removed"]
                and r["filler"].startswith("FILLER_") and r["x"] % SITE == r["y"] % 3780 == 0,
                "Expected a single ordinary neighbor")


def apply(block, db, requested, sites, dirty):
    require(requested == list(NETS) and not dirty, "Different resize targets or simultaneous edits")
    master = db.findMaster(PREFIX + "buf_2")
    require(master.getWidth() == 5 * SITE and master.getHeight() == 3780, "Unexpected buffer size")
    changes = []

    def connections(inst):
        return {t.getMTerm().getName(): t.getNet().getName() for t in inst.getITerms()}

    for name, (a, z) in NETS.items():
        inst = block.findInst(name)
        old = inst.getMaster()
        require(old.getName() == PREFIX + "buf_1" and old.getWidth() == 4 * SITE
                and connections(inst) == {"A": a, "X": z, "VDD": "VPWR", "VSS": "VGND"},
                "Unexpected signal or power connection")
        for net in (a, z):
            require(not list(block.findNet(net).getBTerms()), "Unexpected interface connection")
        right, y = inst.getLocation()
        x = right - SITE
        require((x, y) in sites.free and (x, y) not in sites.used, "No available left site")
        filler, _ = sites.free[x, y]
        neighbor = block.findInst(filler)
        require(neighbor.getMaster().getName() == PREFIX + "fill_1"
                and tuple(neighbor.getLocation()) == (x, y), "Unexpected filler footprint")
        before = connections(inst)
        orient = str(inst.getOrient())
        inst.swapMaster(master)
        inst.setLocation(x, y)
        require(inst.getMaster().getName() == PREFIX + "buf_2" and connections(inst) == before
                and str(inst.getOrient()) == orient, "Buffer exchange changed connections or orientation")
        sites.used.add((x, y))
        sites.touched.add(filler)
        dirty.update((a, z))
        changes.append(dict(instance=name, filler=filler, x=x, y=y))
    return changes
