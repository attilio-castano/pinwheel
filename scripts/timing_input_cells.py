"""Realize only the selected noninverting channels on this 8×4 netlist.

Each chain ends at A on its original buffer. Seven data inputs already
have a delay cell before that point. Bit 5 and reset start at their ports.
A second, independent pass may extend measured data chains or add delay
on the reset port. Never touch enable, clock or the boundary shapes.
"""
from streaming_8x4_e982_native import require

KIND = "dlygate4sd3_1"
SHORT = "dlygate4sd1_1"
BUFFER = "buf_1"
WIDTHS = {KIND: 9 * 480, SHORT: 8 * 480, BUFFER: 4 * 480}
PREFIX = "sg13cmos5l_"
SOURCES = (11212, 11210, 11219, 11214, 11215, None, 11216, 11220)


def describe(counts, extra=None):
    require(counts.keys() <= {f"ui_in[{i}]" for i in range(8)}, "Invalid input channel")
    if extra is None:
        extra = {}
    require(extra.keys() <= counts.keys() | {"rst_n"}, "Unrecognized input extension")
    for bit, key in enumerate(SOURCES):
        port = f"ui_in[{bit}]"
        if port not in counts:
            continue
        n = counts[port]
        require(type(n) is int and 1 <= n <= 3, "Invalid input delay count")
        more = extra.get(port, [])
        require(port not in extra or more in ([KIND], [KIND] * 2, [KIND] * 3), "Invalid additional stages")
        first = f"net{key}" if key else port
        driver = (f"hold{key}", "X") if key else ("PIN", port)
        sink = f"input{bit + 3}"
        cells = []
        for i in range(n + len(more)):
            source = first if not i else cells[-1]["branch"]
            cells.append(dict(instance=f"pw_ui_{bit}_{i}", source=source, branch=f"pw_stage_{bit}_{i}",
                              kind=KIND, port=port))
        yield first, driver, sink, cells
    if "rst_n" in extra:
        require(extra["rst_n"] in ([KIND], [KIND, SHORT], [KIND, BUFFER]), "Invalid reset delay")
        cells = []
        for i, kind in enumerate(extra["rst_n"]):
            source = "rst_n" if not i else cells[-1]["branch"]
            cells.append(dict(instance=f"pw_rst_{i}", source=source, branch=f"pw_rst_stage_{i}",
                              kind=kind, port="rst_n"))
        yield "rst_n", ("PIN", "rst_n"), "input2", cells


def verify(edits, counts, extra=None):
    actual = []
    for cell in edits.get("inputs", []):
        row = cell.copy()
        for k in ("x", "y", "orient", "distance_nm"):
            del row[k]
        actual.append(row)
    wanted = [c for _, _, _, cells in describe(counts, extra) for c in cells]
    require(actual == wanted, "Input stages differ from the delay choice")


def apply(block, db, counts, sites, place, pin_xy, dirty, extra=None, prior=None):
    import odb
    require(bool(extra) == bool(prior), "Expected a matched input prefix and extension")
    if prior:
        verify({"inputs": prior}, counts)
    previous = {r["instance"]: r for r in prior or []}
    result = []
    for first, driver, sink, cells in describe(counts, extra):
        # Reconnect only the final A pin and the net that fed it. The
        # readback reconstructs both the untouched prefix and new suffix.
        while cells and cells[0]["instance"] in previous:
            row = previous.pop(cells.pop(0)["instance"])
            result.append(row)
            first, driver = row["branch"], (row["instance"], "X")
        if not cells:
            continue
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
            master = db.findMaster(PREFIX + row["kind"])
            width = WIDTHS[row["kind"]]
            require(master.getWidth() == width, "Wrong input cell width")
            x, y, orient, cost = sites.take(pin_xy(term), width)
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
    require(not previous, "Unmatched input prefix")
    verify({"inputs": result}, counts, extra)
    return result
