"""Open a four-site pocket by closing only sub-four-site gaps in a row.

Each candidate consists entirely of existing movable footprints and
unblocked passive sites. The pockets are disjoint. No register, clock,
power rail, tie or diode may slide. Displacement is at most three sites.
"""
from collections import defaultdict

from streaming_8x4_e982_native import require

SITE = 480
WIDTH = 4 * SITE
MOVABLE = frozenset("sg13cmos5l_" + k for k in (
    "a21o_1", "a21oi_1", "a221oi_1", "a22oi_1", "and2_1", "and3_1", "and4_1", "buf_1",
    "inv_1", "mux2_1", "nand2_1", "nand2b_1", "nand3_1", "nand3b_1", "nand4_1", "nor2_1",
    "nor2b_1", "nor3_1", "nor4_1", "o21ai_1", "or2_1", "or3_1", "or4_1", "xnor2_1", "xor2_1"))


def pack(start, stop, y, segment, gaps, free):
    """Choose the direction that moves fewer gates and then fewer sites."""
    candidates = []
    for direction in (1, -1):
        anchor = start if direction == 1 else stop - WIDTH
        limit = start + WIDTH if direction == 1 else stop - WIDTH
        positions, moves = [], []
        for x, width, name in segment[::direction]:
            new = max(x, limit) if direction == 1 else min(x, limit - width)
            limit = new + width if direction == 1 else new
            require(start <= new and new + width <= stop and abs(new - x) < WIDTH, "Excess motion")
            positions.extend(range(new, new + width, SITE))
            if new != x:
                moves.append((name, x, new, y, width))
        occupied = set(positions) | set(range(anchor, anchor + WIDTH, SITE))
        require(len(occupied) == len(positions) + 4, "Overlapping gates")
        cost = len(moves), sum(abs(new - x) for _, x, new, _, _ in moves), anchor
        remaining = sorted(set(range(start, stop, SITE)) - occupied)
        candidates.append((cost, dict(slot=(anchor, y, free[gaps[0], y][1]), gaps=gaps.copy(),
                                      moves=moves, remaining=remaining)))
    return min(candidates, key=lambda t: t[0])[1]


def pockets(cells, free, limit):
    """Index disjoint pockets. Leave existing buffer-sized gaps untouched."""
    require(1 <= limit <= 6, "Unexpected local search radius")
    rows = defaultdict(list)
    for name, (x, y, width) in cells.items():
        require(x % SITE == width % SITE == 0 and width > 0, "Off-grid candidate")
        rows[y].append((x, width, name))
    found = {}
    for y, row in sorted(rows.items()):
        row.sort()
        end = 0
        for i, (x, _, _) in enumerate(row):
            start = x
            while start > end and x - start < WIDTH and (start - SITE, y) in free:
                start -= SITE
            if x == start or x - start == WIDTH:
                continue
            gaps = list(range(start, x, SITE))
            stop = x
            for j in range(i, min(i + limit, len(row))):
                xx, width, _ = row[j]
                if xx != stop:
                    break
                stop = xx + width
                while (stop, y) in free and stop - xx - width < WIDTH:
                    gaps.append(stop)
                    stop += SITE
                if stop - xx - width == WIDTH:
                    break
                if len(gaps) >= 4:
                    found[f"!{start}_{y}"] = pack(start, stop, y, row[i:j+1], gaps, free)
                    end = stop
                    break
    return found


def candidates(block, sites, limit):
    cells = {}
    for inst in block.getInsts():
        master = inst.getMaster()
        if master.getName() not in MOVABLE or inst.getName().startswith("clk"):
            continue
        nets = [it.getNet() for it in inst.getITerms() if not it.isSpecial()]
        if all(net and str(net.getSigType()) == "SIGNAL" and not net.isSpecial()
               and not list(net.getBTerms()) and 2 <= len(list(net.getITerms())) <= 9
               and net.getWire() is not None and str(net.getWireType()) == "ROUTED" for net in nets):
            cells[inst.getName()] = (*inst.getLocation(), master.getWidth())
    return pockets(cells, sites.free, limit)


def apply(block, sites, plans, chosen):
    slides = []
    for key in sorted(set(chosen) & plans.keys()):
        plan = plans[key]
        y = plan["slot"][1]
        for x in plan["gaps"]:
            sites.used.add((x, y))
            sites.touched.add(sites.free.pop((x, y))[0])
        for name, x, new, row, width in plan["moves"]:
            inst = block.findInst(name)
            require(tuple(inst.getLocation()) == (x, row) and inst.getMaster().getWidth() == width,
                    "Overlapping moves")
            inst.setLocation(new, row)
            nets = sorted(it.getNet().getName() for it in inst.getITerms() if not it.isSpecial())
            require(nets, "No signal pins on moved gate")
            slides.append(dict(instance=name, x=x, new=new, y=row, width=width, nets=nets))
    # All original gaps are marked used. Return any uncovered space,
    # including sites formerly occupied by the moved gates, explicitly.
    refill = [(pos, plans[key]["slot"][1], plans[key]["slot"][2])
              for key in sorted(set(chosen) & plans.keys()) for pos in plans[key]["remaining"]]
    return slides, refill
