"""Add uniform noninverting stages only after the 12 final AND gates.

Keep both original control trees, all fanouts and each boundary terminal.
Match the complete existing point-to-point connections before editing.
"""
from streaming_8x4_e982_native import require

KIND = "dlygate4sd3_1"
PREFIX = "sg13cmos5l_"
OUTPUTS = tuple(f"{p}[{i}]" for p, n in (("uio_oe", 3), ("uio_out", 3), ("uo_out", 6)) for i in range(n))


def describe(depth):
    require(type(depth) is int and 0 <= depth <= 2, "Invalid output stages")
    if not depth:
        return
    for index, pin in enumerate(OUTPUTS):
        rows = []
        for j in range(depth):
            rows.append(dict(instance=f"pw_output_{index}_{j}", kind=KIND, port=pin,
                             branch=f"pw_out_net_{index}_{j}"))
        yield pin, f"_{45 + index}_", rows


def verify(edits, depth):
    actual = []
    for cell in edits.get("outputs", []):
        row = cell.copy()
        for key in ("x", "y", "orient", "distance_nm"):
            del row[key]
        actual.append(row)
    require(actual == [r for _, _, chain in describe(depth) for r in chain], "Different output stages")


def apply(block, db, depth, sites, place, pin_xy, dirty):
    import odb
    master = db.findMaster(PREFIX + KIND)
    width = 9 * 480
    require(master.getWidth() == width and depth, "Unexpected output stage")
    result = []
    for pin, name, rows in describe(depth):
        inst = block.findInst(name)
        require(inst.getMaster().getName() == PREFIX + "and3_1", "Original output gate changed")
        term = inst.findITerm("X")
        net = term.getNet()
        require(net.getName() == pin and net.getWire() is not None and len(list(net.getITerms())) == 1
                and [b.getName() for b in net.getBTerms()] == [pin], "Output no longer point to point")
        anchor = pin_xy(term)
        dirty.add(pin)
        for row in rows:
            x, y, orient, cost = sites.take(anchor, width)
            require(cost <= 100000, "No nearby output site")
            cell = place(master, row["instance"], x, y, orient)
            branch = odb.dbNet_create(block, row["branch"])
            branch.setSigType("SIGNAL")
            term.connect(branch)
            cell.findITerm("A").connect(branch)
            term = cell.findITerm("X")
            dirty.add(row["branch"])
            result.append(dict(row, x=x, y=y, orient=orient, distance_nm=cost))
        term.connect(net)
    verify({"outputs": result}, depth)
    return result
