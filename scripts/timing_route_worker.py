"""Insert noninverting data cells on private register leaves of the 8×4 ODB.

Only the offline OpenROAD interpreter runs native(). Source ODB, scripts
and the Lean-selected plan are read-only mounts. Unit: one 480 nm site.
"""
from bisect import bisect_left
from collections import defaultdict
from pathlib import Path
import re

from streaming_8x4_e982_fanout_trial import FILLERS, blocked_sites, pin_xy
from streaming_8x4_e982_native import read, require, sha, write
from streaming_tt_apply_fanout import checked_tcl
import timing_antenna
import timing_guides
import timing_input_cells
import timing_output_cells
import timing_placement
import timing_resize
import timing_relocate
import timing_slide

PREFIX = "sg13cmos5l_"
SITE, HEIGHT = 480, 3780
PASSIVE = FILLERS | {PREFIX + "decap_4", PREFIX + "decap_8"}
CELL_SITES = {"buf_1": 4, "dlygate4sd1_1": 8, "dlygate4sd2_1": 8, "dlygate4sd3_1": 9}
CELLS = set(CELL_SITES)
# Maximum centre-to-D Manhattan distances in nm, tightest class first.
LOCAL_LIMITS = {"buf_bus8": 8000, "buf_tandem": 8000, "buf_local": 8000, "buf_close": 16000,
                "buf_bus30": 30000, "buf_near": 30000}


def shield_order(cells):
    require(cells and all(p.endswith("/D") and k in (*LOCAL_LIMITS, "buf_1", "dlygate4sd1_1")
                          for p, k in cells.items()), "Unknown shield edit")
    for name in LOCAL_LIMITS:
        yield {p: "buf_1" for p, k in cells.items() if k == name}
    yield {p: k for p, k in cells.items() if k not in LOCAL_LIMITS}


def leaf_order(choices):
    """Reserve local space for the nine-site delay and restricted buffers first."""
    priority = {p: "buf_1" if k == "buf_close" else k for p, k in choices.items()
                if k in ("buf_close", timing_input_cells.KIND)}
    return priority, {p: k for p, k in choices.items() if p not in priority}


class Sites:
    """Index contiguous replaceable sites by row, excluding power stripes."""

    def __init__(self, fillers, blocked):
        self.free = {}
        self.rows = defaultdict(list)
        self.touched = set()
        self.used = set()
        for name, (x, y, width, orient) in fillers.items():
            require(x % SITE == width % SITE == 0 and y % HEIGHT == 0, "Off-grid filler")
            for pos in range(x, x + width, SITE):
                require((pos, y) not in self.free, "Overlapping fillers")
                self.free[pos, y] = (name, orient)
        for x0, y0, x1, y1 in blocked:
            for y in range(y0, y1, HEIGHT):
                for x in range(x0, x1, SITE):
                    self.free.pop((x, y), None)
        for x, y in self.free:
            self.rows[y].append(x)
        for xs in self.rows.values():
            xs.sort()

    def take(self, anchor, width):
        """Minimize Manhattan distance to the D pin. Ties use fewer lost fillers."""
        require(width > 0 and width % SITE == 0, "Off-grid cell")
        tx, ty = anchor[0] - width // 2, anchor[1] - HEIGHT // 2
        best = None
        for y in sorted(self.rows, key=lambda row: (abs(row - ty), row)):
            dy = abs(y - ty)
            if best and dy > best[0]:
                break
            xs = self.rows[y]
            mid = bisect_left(xs, tx)
            for direction, first in ((-1, mid - 1), (1, mid)):
                for i in range(first, len(xs) if direction > 0 else -1, direction):
                    x = xs[i]
                    cost = abs(x - tx) + dy
                    if best and cost > best[0]:
                        break
                    if (x, y) not in self.free:
                        continue
                    orient = self.free[x, y][1]
                    sites = range(x, x + width, SITE)
                    if not all(self.free.get((p, y), (None, None))[1] == orient for p in sites):
                        continue
                    lost = {self.free[p, y][0] for p in sites} - self.touched
                    candidate = (cost, len(lost), x, y, orient)
                    best = min(best, candidate) if best else candidate
        require(best, "No contiguous legal footprint")
        cost, _, x, y, orient = best
        for pos in range(x, x + width, SITE):
            self.used.add((pos, y))
            self.touched.add(self.free.pop((pos, y))[0])
        return x, y, orient, cost


def passive_slots(sites):
    """Disjoint four-site footprints left after placing the wide cells."""
    result = {}
    for y, xs in sites.rows.items():
        end = 0
        for x in xs:
            if x < end or (x, y) not in sites.free:
                continue
            orient = sites.free[x, y][1]
            if all(sites.free.get((p, y), (None, None))[1] == orient for p in range(x, x + 4 * SITE, SITE)):
                result[f"@{x}_{y}"] = (x, y, orient)
                end = x + 4 * SITE
    return result


def shared_sites(block, sites, choices, capacity, slide, close):
    """A surviving reset donor always keeps its original FF. Move displaced loads only."""
    import odb
    reset, sources, positions = {}, {}, {}
    for instance in block.getInsts():
        if instance.getMaster().getName() != PREFIX + "dfrbpq_1":
            continue
        pin = instance.getName() + "/D"
        sink = instance.findITerm("RESET_B")
        net = sink.getNet()
        require(len(list(net.getITerms())) == 2, "Expected one dedicated reset source and load")
        driver, = [it for it in net.getITerms() if str(it.getIoType()) == "OUTPUT"]
        tie = driver.getInst()
        require(tie.getMaster().getName() == PREFIX + "tiehi" and tie.getMaster().getWidth() == 4 * SITE
                and driver.getMTerm().getName() == "L_HI" and not list(net.getBTerms())
                and not net.isSpecial() and str(net.getSigType()) == "SIGNAL"
                and str(net.getWireType()) == "ROUTED", "Unrecognized reset source")
        reset[pin] = pin_xy(sink)
        sources[pin] = sink, net, tie
        positions[pin] = (*tie.getLocation(), str(tie.getOrient()))
    require(len(reset) == 6039 and choices.keys() <= reset.keys(), "Changed state inventory")
    locations, anchors = {}, {}
    for pin, kind in sorted(choices.items()):
        sink = block.findInst(pin[:-2]).findITerm("D")
        driver, = [it for it in sink.getNet().getITerms() if str(it.getIoType()) == "OUTPUT"]
        if kind == "buf_1":
            anchors[pin] = tuple((a + b) // 2 for a, b in zip(pin_xy(sink), pin_xy(driver)))
        else:
            locations[pin] = sites.take(pin_xy(sink), 8 * SITE)
    positions.update(passive_slots(sites))
    pockets = timing_slide.candidates(block, sites, slide) if slide else {}
    positions.update({k: plan["slot"] for k, plan in pockets.items()})
    centers = {k: (x + 2 * SITE, y + HEIGHT // 2) for k, (x, y, _) in positions.items()}
    chosen, displaced = timing_placement.assign(centers, anchors, reset, capacity, 165000, close)
    for pin, slot in chosen.items():
        x, y, orient = positions[slot]
        distance = timing_placement.distance(pin_xy(block.findInst(pin[:-2]).findITerm("D")), centers[slot])
        locations[pin] = x, y, orient, distance
        if slot not in reset and slot not in pockets:
            for p in range(x, x + 4 * SITE, SITE):
                sites.used.add((p, y))
                sites.touched.add(sites.free.pop((p, y))[0])
    slides, refill = timing_slide.apply(block, sites, pockets, chosen.values())
    moves = []
    for pin, donor in sorted(displaced.items()):
        sink, net, tie = sources[pin]
        _, live, keep = sources[donor]
        moves.append(dict(pin=pin, tie=tie.getName(), removed=net.getName(), donor=donor, kept=keep.getName(),
                          net=live.getName(), distance_nm=timing_placement.distance(reset[pin], centers[donor])))
        sink.connect(live)
        odb.dbInst.destroy(tie)
        require(not list(net.getITerms()), "Lost reset terminal")
        odb.dbNet.destroy(net)
    return locations, moves, slides, refill


def native():
    import odb
    from openroad import Design, Tech

    out = Path("/work/export")
    plan = read("/work/request.json")
    require(sha("/work/input.odb") == plan.get("parent_odb_sha256", plan["odb_sha256"])
            and sha("/work/typ.lib") == plan["lib_sha256"]
            and sha(__file__) == plan["worker_sha256"]
            and sha(timing_guides.__file__) == plan["guides_sha256"], "Worker inputs changed")
    tech = Tech()
    tech.readLiberty("/work/typ.lib")
    design = Design(tech)
    design.readDb("/work/input.odb")
    block, db = design.getBlock(), design.getDb()
    fillers = {i.getName(): (*i.getLocation(), i.getMaster().getWidth(), str(i.getOrient()))
               for i in block.getInsts() if i.getMaster().getName() in PASSIVE and not i.getName().startswith("pw_tail_")}
    blocked = blocked_sites(block)
    sites = Sites(fillers, blocked)
    journal, edits, dirty = [], [], set()

    def tcl(command):
        print(command[:150], flush=True)
        return checked_tcl(design, command, journal)

    def place(master, name, x, y, orient):
        instance = odb.dbInst_create(block, master, name)
        instance.setOrient(orient)
        instance.setLocation(x, y)
        instance.setPlacementStatus("PLACED")
        for pin, rail in (("VDD", "VPWR"), ("VSS", "VGND")):
            term = instance.findITerm(pin)
            term.connect(block.findNet(rail))
            term.setSpecial()
        return instance

    def restore(refill):
        first = len(refill)
        # Recover the free part of each disturbed footprint, preserving all untouched fillers.
        for name in sorted(sites.touched):
            x, y, width, orient = fillers[name]
            odb.dbInst.destroy(block.findInst(name))
            for pos in range(x, x + width, SITE):
                if (pos, y) not in sites.used:
                    refill.append((pos, y, orient))
        for ix, (x, y, orient) in enumerate(refill[first:], first):
            place(db.findMaster(PREFIX + "fill_1"), f"pw_tail_{ix}", x, y, orient)

    def add_leaves(rows, choices, locations, offset=0, *, long_leaf=False):
        order = sorted(choices.items(), key=lambda p: (p[1] == "buf_1", p[0]))
        for ix, (pin, kind) in enumerate(order, len(rows) + offset):
            require(kind in CELLS and pin.endswith("/D"), "Unexpected cell or register pin")
            require(long_leaf or kind != timing_input_cells.KIND, "D3 requires a priority register site")
            instance = block.findInst(pin[:-2])
            require(instance.getMaster().getName() == PREFIX + "dfrbpq_1", "Wrong register")
            sink = instance.findITerm("D")
            source = sink.getNet()
            require(len(list(source.getITerms())) == 2 and not list(source.getBTerms())
                    and source.getName() not in dirty, "Not a private D leaf")
            driver, = [it for it in source.getITerms() if str(it.getIoType()) == "OUTPUT"]
            master = db.findMaster(PREFIX + kind)
            require(master.getWidth() == CELL_SITES[kind] * SITE, "Unexpected library width")
            x, y, orient, cost = locations[pin] if locations else sites.take(pin_xy(sink), master.getWidth())
            name = f"pw_delay_{ix}"
            cell = place(master, name, x, y, orient)
            branch = odb.dbNet_create(block, f"pw_delayed_{ix}")
            branch.setSigType("SIGNAL")
            cell.findITerm("A").connect(source)
            cell.findITerm("X").connect(branch)
            sink.connect(branch)
            dirty.update((source.getName(), branch.getName()))
            rows.append(dict(instance=name, pin=pin, kind=kind, x=x, y=y, orient=orient,
                              distance_nm=cost, driver=[driver.getInst().getName(), driver.getMTerm().getName()],
                              source=source.getName(), branch=branch.getName()))

    if plan.get("parent_odb_sha256"):
        require(sha("/work/parent.json") == plan["parent_edits_sha256"], "Parent edits changed")
        original = read("/work/parent.json")
        antenna = tcl("check_antennas -report_file /work/export/before.rpt")
        require(int(antenna) == plan["parent_antenna"], "Parent antenna count changed")
        if plan["inspect"]:
            write(out / "native.json", dict(antenna=antenna, markers=None, journal=journal))
            return
        dirty.update(plan["reroute"])
        protect = plan.get("protection")
        if protect:
            hits = timing_antenna.violations((out / "before.rpt").read_text(), int(antenna))
            require(not plan.get("insert_inputs") and sha(timing_antenna.__file__) == plan["diode_worker_sha256"]
                    and timing_antenna.plan(hits, original) == protect["cells"], "Changed protection targets")
            placed = timing_antenna.apply(block, db, protect["cells"], sites, place, pin_xy, dirty)
            original.setdefault("diodes", []).extend(placed)
        if plan.get("insert_inputs"):
            require("inputs" not in original and plan["insert_inputs"]["chains"] == plan["chains"]
                    and sha(timing_input_cells.__file__) == plan["input_worker_sha256"], "Input plan changed")
            original["inputs"] = timing_input_cells.apply(block, db, plan["chains"], sites, place, pin_xy, dirty)
            add_leaves(original["edits"], plan["insert_inputs"]["extra"], {})
        reserve = plan.get("reserve")
        if reserve:
            require(not (protect or plan.get("insert_inputs") or "pads" in original)
                    and reserve["pins"] == plan["pads"], "Bad reserve pass")
            original["pads"] = []
            add_leaves(original["pads"], dict.fromkeys(reserve["pins"], "buf_1"), {}, len(original["edits"]))
        extension = plan.get("extend")
        if extension:
            require(not (protect or plan.get("insert_inputs") or reserve)
                    and extension["extra"] == plan["extension"]
                    and sha(timing_input_cells.__file__) == plan["input_worker_sha256"], "Bad extension request")
            original["inputs"] = timing_input_cells.apply(
                block, db, plan["chains"], sites, place, pin_xy, dirty, plan["extension"], original["inputs"])
            leaves = extension.get("leaves", {})
            if leaves:
                require("leaves" not in original and leaves == plan["leaves"], "Unexpected local repair")
                offset = len(original["edits"]) + len(original.get("pads", []))
                original["leaves"] = []
                # The tighter setup budget gets first choice of passive sites.
                priority, rest = leaf_order(leaves)
                add_leaves(original["leaves"], priority, {}, offset, long_leaf=True)
                add_leaves(original["leaves"], rest, {}, offset)
        outputs = plan.get("output_screen")
        if outputs:
            require(not (protect or plan.get("insert_inputs") or reserve or extension or "outputs" in original)
                    and outputs["depth"] == plan["output_depth"]
                    and sha(timing_output_cells.__file__) == plan["output_worker_sha256"], "Bad output request")
            original["outputs"] = timing_output_cells.apply(
                block, db, outputs["depth"], sites, place, pin_xy, dirty)
        resize = plan.get("resize_screen")
        if resize:
            require(not (protect or plan.get("insert_inputs") or reserve or extension or outputs)
                    and "resized" not in original and plan["sized_cells"] == resize["cells"]
                    and sha(timing_resize.__file__) == plan["resize_worker_sha256"], "Bad sizing request")
            original["resized"] = timing_resize.apply(block, db, resize["cells"], sites, dirty)
        shield = plan.get("mix_screen")
        if shield:
            require(not (protect or plan.get("insert_inputs") or reserve or extension or outputs or resize or dirty)
                    and "resized" in original and "mixed" not in original and shield["cells"] == plan["mixed_cells"],
                    "Expected one private repair on the resized layout")
            offset = sum(len(original[key]) for key in ("edits", "pads", "leaves"))
            rows = original["mixed"] = []
            reserved = {}
            if plan.get("bank_sites"):
                require(sha(timing_relocate.__file__) == plan["relocate_sha256"], "Different bank code")
                reserved = timing_relocate.apply(block, original, shield["cells"], pin_xy, dirty)
            for group in shield_order(shield["cells"]):
                locations = {p: reserved[p] for p in group if p in reserved}
                require(not locations or locations.keys() == group.keys(), "Partial bank allocation")
                add_leaves(rows, group, locations, offset)
            timing_relocate.verify(original, plan.get("bank_sites", False))
            for row in rows:
                kind = shield["cells"][row["pin"]]
                if kind in LOCAL_LIMITS:
                    require(row["distance_nm"] <= LOCAL_LIMITS[kind],
                            f"No close buffer at {row['pin']}, {row['distance_nm']} nm")
        if protect or plan.get("insert_inputs") or reserve or extension or outputs or resize or shield:
            restore(original["refill"])
            original["removed"] = sorted(set(original["removed"]) | sites.touched)
        timing_resize.verify(original, plan.get("sized_cells", []))
        write(out / "edits.json", original)
        return reroute(block, db, tcl, journal, dirty, True, plan)

    locations, moves, slides, refill = {}, [], [], []
    if plan.get("share"):
        require(sha(timing_placement.__file__) == plan["placement_sha256"] and
                sha(timing_slide.__file__) == plan["slide_sha256"], "Placement code changed")
        locations, moves, slides, refill = shared_sites(block, sites, plan["choices"], plan["share"],
                                                       plan["slide"], plan["close"])

    add_leaves(edits, plan["choices"], locations)
    restore(refill)
    require(len(dirty) == 2 * len(edits) > 0, "Inconsistent edit count")
    dirty.update(m["net"] for m in moves)
    dirty.update(n for m in slides for n in m["nets"])
    write(out / "edits.json", dict(edits=edits, removed=sorted(sites.touched), refill=refill, moves=moves,
                                   slides=slides))
    reroute(block, db, tcl, journal, dirty, bool(moves or slides), plan)


def reroute(block, db, tcl, journal, dirty, allow, plan):
    import odb
    out = Path("/work/export")
    adjustment = plan["adjustment"]
    require(dirty and adjustment in (0, 0.1, 0.2, 0.3), "Unknown route policy")
    for name in sorted(dirty):
        require(re.fullmatch(r"[A-Za-z0-9_.\[\]]+", name), "Unsafe net spelling")
        net = block.findNet(name)
        require(str(net.getSigType()) == "SIGNAL" and not net.isSpecial()
                and (net.getWire() is None or str(net.getWireType()) == "ROUTED"), "Protected route touched")
        if net.getWire() is not None:
            odb.dbWire.destroy(net.getWire())
        net.clearGuides()
        net.setWireType("ROUTED")
    tcl("set_thread_count 1")
    tcl("check_placement -verbose")
    tcl("write_db /work/export/placed.odb")
    tcl("set_routing_layers -signal Metal2-Metal4 -clock Metal2-Metal4")
    tcl(f"set_global_routing_layer_adjustment * {adjustment}")
    tcl("set_nets_to_route {" + " ".join(sorted(dirty)) + "}")
    tcl("global_route -guide_file /work/export/eco.guide" + (" -allow_congestion" if allow else ""))
    if plan["guide_um"]:
        timing_guides.narrow(block, db, out, dirty, plan["guide_um"] * 1000)
    tcl("detailed_route -droute_end_iter 16 -or_seed 42 -verbose 1 -output_drc /work/export/route.drc")
    tcl("check_placement -verbose")
    markers = int(tcl("drt::detailed_route_num_drvs"))
    antenna = tcl("check_antennas -report_file /work/export/after.rpt")
    for name in dirty:
        require(block.findNet(name).getWire() is not None, f"Unrouted edited net {name}")
    for i in block.getInsts():
        for pin, rail in (("VDD", "VPWR"), ("VSS", "VGND")):
            require(i.findITerm(pin).getNet().getName() == rail, f"Bad rail {i.getName()}/{pin}")
    tcl("write_db /work/export/design.odb")
    tcl("write_def /work/export/design.def")
    tcl("write_verilog /work/export/implemented.v")
    write(out / "native.json", dict(markers=markers, antenna=antenna, rail_instances=len(list(block.getInsts())),
                                    journal=journal))


if __name__ == "__main__":
    native()
