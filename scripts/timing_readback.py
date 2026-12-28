"""Reconstruct the allowed changes from frozen DEF and Verilog, independently of OpenDB."""
from collections import Counter
from decimal import Decimal
import re

from streaming_8x4_e982_fanout_trial import def_nets, terminals
from streaming_8x4_enclosure_admission import def_components
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from submission_precheck import TOP, VIEWS, release
import submission_extract as extraction
import timing_antenna
import timing_closure as tc
import timing_input_cells as inputs
import timing_output_cells as outputs
import timing_resize as resize
import timing_relocate as relocate
from timing_route_worker import PREFIX, CELLS, CELL_SITES, PASSIVE, LOCAL_LIMITS
from timing_slide import MOVABLE, SITE


def splits(before, changes, pads=()):
    """Every edit splits exactly one private net. Return expected changed terminals."""
    expected = {}
    for index, row in enumerate([*changes, *pads]):
        pin, cell, driver = row["pin"], row["instance"], tuple(row["driver"])
        source, branch = row["source"], row["branch"]
        capture = (pin.removesuffix("/D"), "D")
        if source in expected:
            # A second pass may split an earlier buffer's output, still
            # with exactly one D load. Never split its input or a fanout.
            require(index >= len(changes), "Repeated first-pass source")
            ends = expected[source]
        else:
            ends = terminals(before[source])
        require(pin.endswith("/D") and driver != capture and ends == {driver, capture}
                and branch not in expected and branch not in before and row["kind"] in CELLS,
                "Not a private D net")
        expected[source] = {driver, (cell, "A")}
        expected[branch] = {(cell, "X"), capture}
    return expected


def input_splits(before, counts, extra=None):
    changed = {}
    for first, driver, sink, cells in inputs.describe(counts, extra):
        require(terminals(before[first]) == {driver, (sink, "A")}, "Unexpected input branch")
        for row in cells:
            require(row["branch"] not in before, "Reusing an existing input branch")
            changed[row["source"]] = {driver, (row["instance"], "A")}
            driver = row["instance"], "X"
        changed[cells[-1]["branch"]] = {driver, (sink, "A")}
    return changed


def output_splits(before, depth):
    changed = {}
    for port, name, cells in outputs.describe(depth):
        driver = (name, "X")
        require(terminals(before[port]) == {driver, ("PIN", port)}, "Unexpected output branch")
        for row in cells:
            require(row["branch"] not in before, "Reusing an output branch")
            changed[row["branch"]] = {driver, (row["instance"], "A")}
            driver = row["instance"], "X"
        changed[port] = {driver, ("PIN", port)}
    return changed


def secondary(edits):
    return [*edits.get("pads", []), *edits.get("leaves", []), *edits.get("mixed", [])]


def check_mixed(edits, choices):
    rows = edits.get("mixed", [])
    require(len(rows) == len(choices) and {r["pin"] for r in rows} == choices.keys(),
            "Missing or duplicate mixed repair")
    for row in rows:
        choice = choices[row["pin"]]
        expected = "buf_1" if choice in LOCAL_LIMITS else choice
        require(row["pin"].endswith("/D") and expected == row["kind"] and expected in ("buf_1", "dlygate4sd1_1")
                and row["distance_nm"] >= 0
                and (choice not in LOCAL_LIMITS or row["distance_nm"] <= LOCAL_LIMITS[choice]),
                "Unrequested cell or excessive mixed repair distance")


def verify_word(price, netlist, edits):
    """Allow this second buffer only on the specific private NOR-to-word path."""
    pin = relocate.WORD
    prior = [r for r in [*edits["edits"], *edits.get("pads", []), *edits.get("leaves", [])]
             if r["pin"] == pin]
    require(price == "buf_bus8" and len(prior) == 1, "Expected a single word delay")
    old, = prior
    reg, body = netlist[pin[:-2]]
    master, spec = netlist["engine.core._5822_._136_"]
    cell, delay = netlist["pw_delay_2426"]
    require(reg == PREFIX + "dfrbpq_1" and ".D(pw_delayed_2426)" in body
            and master == PREFIX + "nor2b_1" and r".Y(\engine.core._5822_.Y [7])" in spec
            and cell == PREFIX + "buf_1" and r".A(\engine.core._5822_.Y [7])" in delay
            and ".X(pw_delayed_2426)" in delay and old["kind"] == "buf_1" and old["distance_nm"] <= 11000
            and old["source"] == "engine.core._5822_.Y[7]" and old["branch"] == "pw_delayed_2426"
            and old["instance"] == "pw_delay_2426" and old["driver"] == ["engine.core._5822_._136_", "Y"],
            "Changed bit-7 driver, register or first buffer")


def bus_cells(choices, netlist, edits, *, word=False):
    """Restrict the special buffer estimates to named NOR branches."""
    pins = {p: k for p, k in choices.items() if k in ("buf_bus8", "buf_bus30", "buf_tandem")}
    if word:
        verify_word(pins.pop(relocate.WORD, None), netlist, edits)
    if not pins:
        return
    original = {}
    for row in [*edits["edits"], *edits.get("pads", []), *edits.get("leaves", [])]:
        if row["pin"] in pins:
            require(row["pin"] not in original and row["kind"] == "buf_1" and
                    pins[row["pin"]] in ("buf_bus30", "buf_tandem"),
                    "Only a single earlier buffer is allowed on a bus repair")
            original[row["pin"]] = row
    drivers = {}
    for cell, (kind, spec) in netlist.items():
        if kind == PREFIX + "nor2b_1" and cell.startswith("engine.frontend._2028_."):
            hit = re.search(r"\.Y\(\\engine\.frontend\._2028_\.Y \[(\d+)\]\)", spec)
            if hit:
                drivers[hit[1]] = cell
    for pin in pins:
        master, body = netlist[pin[:-2]]
        old = original.get(pin)
        if pins[pin] == "buf_tandem":
            require(old and pin == "engine.frontend._1102_/D" and old["instance"] == "pw_delay_4991"
                    and old["source"] == "engine.frontend._2028_.Y[56]" and old["distance_nm"] <= 8000,
                    "Expected the short, already buffered bit 56")
        if old:
            require(f".D({old['branch']})" in body and netlist[old["instance"]][0] == PREFIX + "buf_1",
                    "Unexpected bus delay")
            found = re.fullmatch(r"engine\.frontend\._2028_\.Y\[(\d+)\]", old["source"])
        else:
            found = re.search(r"\.D\(\\engine\.frontend\._2028_\.Y \[(\d+)\]\)", body)
        require(master == PREFIX + "dfrbpq_1" and found and found[1] in drivers
                and (not old or old["driver"] == [drivers[found[1]], "Y"]),
                "Matched price used outside the measured NOR bank")


def d_xy(register):
    """Recover the D pin centre using the pinned dfrbpq_1 LEF rectangle in nm."""
    master, record = register
    x, y, orient = re.search(rb"\+ PLACED \( (\d+) (\d+) \) (\w+) ;", record).groups()
    require(master == b"sg13cmos5l_dfrbpq_1" and orient in (b"N", b"FN", b"FS", b"S"), "Wrong register")
    # D has x bounds 255 and 600. Apply the mirror before flooring the midpoint.
    dx = int(x) + ((2 * 12960 - 255 - 600) // 2 if orient in (b"FN", b"S") else (255 + 600) // 2)
    dy = int(y) + (3780 - 1480 if orient in (b"FS", b"S") else 1480)
    return dx, dy


def distance(row, register):
    dx, dy = d_xy(register)
    return abs(dx - (row["x"] + SITE * CELL_SITES[row["kind"]] // 2)) + abs(dy - (row["y"] + 1890))


def check_leaves(edits, requested):
    rows = edits.get("leaves", [])
    expected = {p: "buf_1" if k == "buf_close" else k for p, k in requested.items()}
    require(len(rows) == len(expected) and {r["pin"]: r["kind"] for r in rows} == expected
            and not expected.keys() & {tc.CRC, tc.REQUEST}
            and all(k in CELLS for k in expected.values()), "Wrong additional register delays")


def additions(edits):
    return [*edits["edits"], *secondary(edits), *edits.get("inputs", []), *edits.get("outputs", [])]


def placed(edits):
    return additions(edits) + edits.get("diodes", [])


def resets(before, moves, capacity):
    """Prove by enumeration that only private, constant HIGH reset trees coalesce."""
    removed, loads, expected = set(), set(), {}
    require(0 <= capacity <= 7, "Unexpected reset policy")
    for move in moves:
        source, donor = move["removed"], move["net"]
        pin, kept = move["pin"], move["donor"]
        load = (pin[:-2], "RESET_B")
        original = {(kept[:-2], "RESET_B"), (move["kept"], "L_HI")}
        require(kept.endswith("/D") and pin.endswith("/D") and source != donor and pin != kept
                and source not in removed and load not in loads
                and terminals(before[source]) == {load, (move["tie"], "L_HI")}
                and terminals(before[donor]) == original and
                all(b"+ USE SIGNAL" in before[n] for n in (source, donor)), "Unexpected reset source")
        removed.add(source)
        loads.add(load)
        expected.setdefault(donor, original.copy()).add(load)
        require(len(expected[donor]) <= 2 + capacity, "Excess reset fanout")
    require(not removed & expected.keys(), "Removed live donor")
    return removed, expected


def widths_nm(lef):
    pattern = r"MACRO (sg13cmos5l_\w+)\s.*?SIZE ([0-9.]+) BY 3.78 ;"
    return {kind.encode(): int(1000 * Decimal(width)) for kind, width in re.findall(pattern, lef, re.S)}


def footprints(old, new, removed, added, edits, lef):
    """Reconstruct occupancy independently, including vacated sites and tiny gaps."""
    widths = widths_nm(lef)
    before, after = set(), set()

    def position(record, occupied):
        kind, text = record
        x, y, orientation = re.search(rb"\+ PLACED \( (\d+) (\d+) \) (\w+) ;", text).groups()
        x, y = int(x), int(y)
        require(x % SITE == widths[kind] % SITE == 0 and y % 3780 == 0, "Placement off grid")
        sites = {(p, y) for p in range(x, x + widths[kind], SITE)}
        require(not sites & occupied, "Overlapping changed footprints")
        occupied.update(sites)
        return x, y, orientation.decode()

    for k in removed:
        position(old[k], before)
    planned = {r["instance"]: (r["x"], r["y"], r["orient"]) for r in placed(edits)}
    planned.update({f"pw_tail_{i}": tuple(row) for i, row in enumerate(edits["refill"])})
    orientations = {"MY": "FN", "MX": "FS", "R0": "N", "R180": "S"}
    for k in added:
        x, y, orient = planned[k.decode()]
        require(position(new[k], after) == (x, y, orientations[orient]), "Inserted location differs")
    moved = set()
    for edit in edits.get("slides", []):
        k = edit["instance"].encode()
        master, original = old[k]
        x, y, orient = position(old[k], before)
        to = edit["new"]
        require(master.decode() in MOVABLE and not k.startswith(b"clk") and
                (x, y, widths[master]) == (edit["x"], edit["y"], edit["width"]) and
                0 < abs(to - x) <= SITE * 3 and position(new[k], after) == (to, y, orient) and
                new[k] == (master, original.replace(f"( {x} {y} )".encode(), f"( {to} {y} )".encode())),
                "Forbidden master, orientation or gate displacement")
        moved.add(k)
    for row in edits.get("resized", []):
        k, filler = row["instance"].encode(), row["filler"].encode()
        master, original = old[k]
        x, y, orient = position(old[k], before)
        left = x - SITE
        target = (PREFIX + "buf_2").encode()
        expected = original.replace(master, target).replace(
            f"( {x} {y} )".encode(), f"( {left} {y} )".encode())
        require(k not in moved and master == (PREFIX + "buf_1").encode() and widths[master] == 4 * SITE
                and widths[target] == 5 * SITE and filler in removed
                and old[filler][0] == (PREFIX + "fill_1").encode()
                and position(old[filler], set())[:2] == (left, y) == (row["x"], row["y"])
                and position(new[k], after) == (left, y, orient) and new[k] == (target, expected),
                "Unexpected resized buffer, footprint or displacement")
        moved.add(k)
    if edits.get("bank_sites"):
        _, slots, shift = relocate.placement(edits)
        for name, target in shift.items():
            k = name.encode()
            master, original = old[k]
            x, y, orient = slots[name]
            tx, ty, facing = slots[target]
            prior = f"( {x} {y} ) {orientations[orient]} ;".encode()
            now = f"( {tx} {ty} ) {orientations[facing]} ;".encode()
            require(k not in moved and master.decode() == relocate.master(name)
                    and new[k][0] == master and widths[master] == relocate.WIDTH and prior in original
                    and position(old[k], before) == (x, y, orientations[orient])
                    and position(new[k], after) == (tx, ty, orientations[facing])
                    and new[k] == (master, original.replace(prior, now)), "Wrong bank displacement")
            moved.add(k)
    require(before == after, "Footprint changed or row hole")
    return moved


def geometry(original, candidate, edits, lef):
    left, old = def_components(original)
    right, new = def_components(candidate)
    header, tail, previous = def_nets(left)
    new_header, new_tail, current = def_nets(right)
    require((header, tail) == (new_header, new_tail), "Non-signal geometry changed")
    removed = {k.encode() for k in edits["removed"]}
    moves = edits.get("moves", [])
    ties = {m["tie"].encode() for m in moves}
    discarded, joined = resets(previous, moves, edits.get("capacity", 0))
    added = {r["instance"].encode(): (PREFIX + r["kind"]).encode() for r in placed(edits)}
    added.update({f"pw_tail_{i}".encode(): (PREFIX + "fill_1").encode() for i in range(len(edits["refill"]))})
    moved = footprints(old, new, removed | ties, added, edits, lef)
    for row in edits.get("mixed", []):
        require(distance(row, new[row["pin"][:-2].encode()]) == row["distance_nm"], "Wrong physical distance")
    require(old.keys() - new.keys() == removed | ties and new.keys() - old.keys() == added.keys()
            and all(old[k][0].decode() in PASSIVE for k in removed)
            and all(old[k][0].decode() == PREFIX + "tiehi" for k in ties) and len(ties) == len(moves)
            and all(new[k][0] == v for k, v in added.items())
            and all(old[k] == new[k] for k in (old.keys() & new.keys()) - moved), "Unexpected cell change")
    if moved:
        for net, record in previous.items():
            if any(n.encode() in moved for n, _ in terminals(record)):
                require(b"+ USE SIGNAL" in record and b"+ FIXED" not in record and b"( PIN " not in record,
                        "Shifted a protected connection")
    expected = splits(previous, edits["edits"], secondary(edits))
    for row in edits.get("diodes", []):
        ends = expected[row["net"]]
        require(len(ends) == 2 and tuple(row["pin"].split("/")) in ends, "Unexpected protected branch")
        ends.add((row["instance"], "A"))
    interface = input_splits(previous, edits.get("chains", {}), edits.get("extension"))
    require(not expected.keys() & interface.keys(), "Overlapping input and D edits")
    expected.update(interface)
    outgoing = output_splits(previous, edits.get("output_depth", 0))
    require(not expected.keys() & outgoing.keys(), "Overlapping output edits")
    expected.update(outgoing)
    require(not expected.keys() & (joined.keys() | discarded), "Overlapping reset and data trees")
    expected.update(joined)
    require(current.keys() == (previous.keys() - discarded) | expected.keys(), "Changed net inventory")
    collateral, clocks = [], []
    for k, record in current.items():
        if k in expected:
            require(terminals(record) == expected[k] and b"+ USE SIGNAL" in record and b"+ ROUTED" in record,
                    f"Wrong split at {k}")
        elif record != previous[k]:
            require(terminals(record) == terminals(previous[k]) and b"+ FIXED" not in previous[k]
                    and b"+ ROUTED" in record, f"Unexpected collateral change at {k}")
            collateral.append(k)
            if b"+ USE CLOCK" in previous[k]:
                require(b"+ USE CLOCK" in record, "Clock type changed")
                clocks.append(k)
            else:
                require(all(b"+ USE SIGNAL" in v for v in (record, previous[k])), "Protected net changed")
    removed_counts = Counter(old[k][0].decode() for k in removed | ties)
    extra = dict(reset_moves=len(moves), donors=len(joined),
                 max_reset_loads=max(len(v) - 1 for v in joined.values())) if moves else {}
    if moved:
        extra["gates_shifted"] = len(moved)
    if edits.get("mixed"):
        extra["mixed_delays"] = len(edits["mixed"])
    if edits.get("resized"):
        extra["buffers_resized"] = len(edits["resized"])
    if interface:
        extra["input_delays"] = len(edits["inputs"])
    if outgoing:
        extra["output_delays"] = len(edits["outputs"])
    return dict(instances=len(new), nets=len(current), retained=len(old) - len(removed | ties),
                split_nets=len(edits["edits"]), collateral=sorted(collateral), clocks=sorted(clocks), **extra,
                removed=dict(removed_counts), added=dict(Counter(v.decode() for v in added.values())))


def statements(text):
    """Restricted to OpenROAD's flat export. Keep escaped identifiers and bus selects distinct."""
    calls, other = {}, []
    for stmt in text.split(";"):
        line = stmt.strip()
        if line.startswith(PREFIX):
            kind, ident, body = line.split(maxsplit=2)
            name = ident.removeprefix(chr(92))
            require(name not in calls, f"Duplicate instance {name}")
            calls[name] = kind, body
        else:
            other.append(line)
    return calls, other


def netlist(original, candidate, edits):
    before, outer = statements(original)
    after, actual = statements(candidate)
    wires = {f"wire {r['branch']}" for r in additions(edits)}
    deleted = [f"wire {m['removed']}" for m in edits.get("moves", [])]
    require(Counter(outer) + Counter(wires) == Counter(actual) + Counter(deleted),
            "Changed declarations or assignments")
    for row in edits.get("moves", []):
        name, net, donor = row["pin"][:-2], row["removed"], row["net"]
        master, body = before[name]
        require(before.pop(row["tie"]) == (PREFIX + "tiehi", f"(.L_HI({net}))")
                and before[row["kept"]] == (PREFIX + "tiehi", f"(.L_HI({donor}))")
                and master == PREFIX + "dfrbpq_1" and body.count(f".RESET_B({net})") == 1,
                "Reset moved from a nonconstant source or unexpected pin")
        before[name] = master, body.replace(f".RESET_B({net})", f".RESET_B({donor})")
    for name in edits["removed"]:
        master, body = before.pop(name)
        require(master in PASSIVE and body == "()", "Removed a signal instance")
    for i in range(len(edits["refill"])):
        require(after.pop(f"pw_tail_{i}") == (PREFIX + "fill_1", "()"), "Bad refill")
    for row in edits.get("diodes", []):
        instance, pin = row["pin"].split("/")
        require(pin in ("A", "D"), "Unexpected protected port")
        (net,) = re.findall(r"\." + pin + r"\(([^()]+)\)", after[instance][1])
        require(net.removeprefix(chr(92)).replace(" ", "") == row["net"] and
                after.pop(row["instance"]) == (timing_antenna.MASTER, f"(.A({net}))"), "Wrong diode connection")
    for row in [*edits["edits"], *secondary(edits)]:
        dst = row["pin"].removesuffix("/D")
        master, body = before[dst]
        (net,) = re.findall(r"\.D\(([^()]+)\)", body)
        require(master == PREFIX + "dfrbpq_1" and net.removeprefix(chr(92)).replace(" ", "") == row["source"],
                "Wrong capture pin")
        branch = row["branch"]
        before[dst] = master, body.replace(f".D({net})", f".D({branch})")
        require(after.pop(row["instance"]) ==
                (PREFIX + row["kind"], f"(.A({net}),\n    .X({branch}))"), "Wrong delay connections")
    for first, _, sink, cells in inputs.describe(edits.get("chains", {}), edits.get("extension")):
        master, body = before[sink]
        require(master == PREFIX + "buf_1" and body.startswith(f"(.A({first}),"), "Wrong input buffer")
        before[sink] = master, body.replace(f".A({first})", f".A({cells[-1]['branch']})")
        for cell in cells:
            expected = f"(.A({cell['source']}),\n    .X({cell['branch']}))"
            require(after.pop(cell["instance"]) == (PREFIX + cell["kind"], expected), "Changed input delay")
    for port, name, cells in outputs.describe(edits.get("output_depth", 0)):
        master, body = before[name]
        require(master == PREFIX + "and3_1" and body.startswith(f"(.X({port}),"), "Wrong final driver")
        before[name] = master, body.replace(f".X({port})", f".X({cells[0]['branch']})")
        for i, cell in enumerate(cells):
            sink = port if i + 1 == len(cells) else cells[i + 1]["branch"]
            expected = f"(.A({cell['branch']}),\n    .X({sink}))"
            require(after.pop(cell["instance"]) == (PREFIX + cell["kind"], expected), "Changed output delay")
    for row in edits.get("resized", []):
        name = row["instance"]
        master, body = before[name]
        require(master == PREFIX + "buf_1" and name in resize.NETS, "Wrong resized instance")
        before[name] = PREFIX + "buf_2", body
    require(before == after, "Unplanned signal-netlist change")


def check(out, timing):
    route = out / "route"
    native = read_json(route / "native.json")
    run = read_json(route / "execution.json")
    request = read_json(out / "request.json")
    edits = read_json(route / "edits.json")
    edits["chains"] = request.get("chains", {})
    edits["extension"] = request.get("extension")
    inputs.verify(edits, edits["chains"], edits["extension"])
    edits["output_depth"] = request.get("output_depth", 0)
    outputs.verify(edits, edits["output_depth"])
    resize.verify(edits, request.get("sized_cells", []))
    timing_antenna.verify(edits, request.get("protected", []))
    edits["capacity"] = request.get("share", 0)
    choices = {r["pin"]: r["kind"] for r in edits["edits"]}
    pads = edits.get("pads", [])
    check_leaves(edits, request.get("leaves", {}))
    check_mixed(edits, request.get("mixed_cells", {}))
    relocate.verify(edits, request.get("bank_sites", False))
    pins = [r["pin"] for r in pads]
    require(pins == request.get("pads", []) and pins == sorted(set(pins)) and
            all(r["kind"] == "buf_1" and r["pin"] not in (tc.CRC, tc.REQUEST) for r in pads) and
            len({r["instance"] for r in placed(edits)}) == len(placed(edits)), "Unexpected reserve buffer")
    require(run["status"] == "completed" and run["exit_code"] == 0
            and run["container_termination"]["status"] == "absent", "Unfinished route")
    require(request["odb_sha256"] == release.ODB and request["matrix_sha256"] == tc.FROZEN_MATRIX
            and request["choices"] == choices and len(choices) == len(edits["edits"]) > 0
            and len({r["instance"] for r in edits["edits"]}) == len(choices), "Unexpected edits")
    file_record(timing.parent / "inputs", "design.def", extraction.DEF)
    file_record(timing / "inputs", "implemented.v", VIEWS[TOP + ".v"])
    name = "sg13cmos5l_stdcell.lef"
    file_record(timing.parent / "inputs", name, extraction.LEF["sg13cmos5l_stdcell/lef/" + name])
    require(request.get("slide", 0) or not edits.get("slides"), "Unrequested gate displacement")
    result = geometry(timing.parent / "inputs/design.def", route / "design.def", edits,
                      (timing.parent / "inputs" / name).read_text())
    require(result["instances"] == native["rail_instances"], "Rail inventory mismatch")
    netlist((timing / "inputs/implemented.v").read_text(), (route / "implemented.v").read_text(), edits)
    markers = native["markers"]
    require((markers == 0) == (not (route / "route.drc").read_text().strip()), "Inconsistent marker count")
    return dict(**result, markers=markers, antenna=int(native["antenna"]),
                request_sha256=digest(out / "request.json"),
                hashes={n: digest(route / n) for n in ("design.def", "implemented.v", "design.odb", "edits.json",
                                                       "native.json", "execution.json", "route.drc")},
                qualified_timing=False)
