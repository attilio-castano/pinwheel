"""Realize only the requested input channels on this specific 8x4 netlist.

The chain ends at A on the original input buffer. Seven channels already
have a delay cell before that point. The fifth bit (zero-based) comes
straight from its port. Do not touch ena, rst_n, clk or the pin shapes.
"""
from streaming_8x4_e982_native import require

WIDTH = 9 * 480
KIND = "dlygate4sd3_1"
PREFIX = "sg13cmos5l_"
SOURCES = (11212, 11210, 11219, 11214, 11215, None, 11216, 11220)


def describe(counts):
    require(counts.keys() <= {f"ui_in[{i}]" for i in range(8)}, "Invalid input channel")
    for bit, key in enumerate(SOURCES):
        port = f"ui_in[{bit}]"
        if port not in counts:
            continue
        n = counts[port]
        require(type(n) is int and 1 <= n <= 3, "Invalid input delay count")
        first = f"net{key}" if key else port
        driver = (f"hold{key}", "X") if key else ("PIN", port)
        sink = f"input{bit + 3}"
        cells = []
        for i in range(n):
            source = first if not i else cells[-1]["branch"]
            cells.append(dict(instance=f"pw_ui_{bit}_{i}", source=source, branch=f"pw_stage_{bit}_{i}",
                              kind=KIND, port=port))
        yield first, driver, sink, cells


def verify(edits, counts):
    actual = []
    for cell in edits.get("inputs", []):
        row = cell.copy()
        for k in ("x", "y", "orient", "distance_nm"):
            del row[k]
        actual.append(row)
    wanted = [c for _, _, _, cells in describe(counts) for c in cells]
    require(actual == wanted, "Input stages differ from the delay choice")


def apply(block, db, counts, sites, place, pin_xy, dirty):
    import odb
    master = db.findMaster(PREFIX + KIND)
    require(master.getWidth() == WIDTH, "Wrong input cell width")
    result = []
    for first, driver, sink, cells in describe(counts):
        target = block.findInst(sink)
        require(target.getMaster().getName() == PREFIX + "buf_1", "Original input buffer changed")
        term = target.findITerm("A")
        net = term.getNet()
        ends = {(it.getInst().getName(), it.getMTerm().getName()) for it in net.getITerms()}
        ends.update(("PIN", b.getName()) for b in net.getBTerms())
        require(ends == {driver, (sink, "A")} and net.getName() == first and net.getWire() is not None,
                "Expected a single existing input sink")
        dirty.add(first)
        for row in cells:
            x, y, orient, cost = sites.take(pin_xy(term), WIDTH)
            require(cost <= 100000, "Input sites are not local")
            cell = place(master, row["instance"], x, y, orient)
            branch = odb.dbNet_create(block, row["branch"])
            branch.setSigType("SIGNAL")
            cell.findITerm("A").connect(net)
            cell.findITerm("X").connect(branch)
            net = branch
            dirty.add(row["branch"])
            result.append(dict(row, x=x, y=y, orient=orient, distance_nm=cost))
        term.connect(net)
    return result
