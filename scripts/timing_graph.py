"""Compile this chip's OpenSTA SDF to a small integer graph and compare native Lean.

This is a reader for the pinned OpenSTA exporter and CMOS5L Liberty syntax,
not a general SDF implementation. No endpoint slack or worst-path choice
goes into the graph. One time unit is 0.01 attoseconds, so the printed
9-decimal ns values and 95/105 percent derates are represented exactly.
"""
import argparse
import ast
from collections import defaultdict
from functools import cache
import itertools
from pathlib import Path
import re
import subprocess
import time

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_precheck import ROOT, TOP
import timing_closure as tc
import timing_measure as tm
from timing_output_cells import OUTPUTS
from timing_transitions import SCHEMA as TRANSITION_SCHEMA, read_edges
from timing_transitions import validate as validate_transitions

FS = 100000
NS = 1000000 * FS
CLOCK = "clk"
FF = "sg13cmos5l_dfrbpq_1"
PORTS = {"rst_n", "ena", *(f"ui_in[{n}]" for n in range(8))}
PAIR = re.compile(r"\((-?\d+\.\d{9})::(-?\d+\.\d{9})\)")
CHECK = re.compile(r"\((HOLD|SETUP) \((posedge|negedge) D\) \(posedge CLK\) (\([^()]*\))\)")
EDGE = re.compile(r"\((INTERCONNECT|IOPATH) (\S+) (\S+) (\([^()]*\))(?: (\([^()]*\)))?\)\)?")
SENSE = {"positive_unate": (0,), "negative_unate": (1,), "non_unate": (0, 1)}


def senses(liberty, used):
    """Use Liberty senses, including each conditional XOR and mux arc."""
    table = {}
    functions = {}
    for master, cell in re.findall(r"^  cell \((\w+)\) \{\n(.*?)^  \}", liberty, re.M | re.S):
        if master not in used or master == FF:
            continue
        formula, = re.findall(r'^      function : "([^"]+)";', cell, re.M)
        functions[master] = truth_table(formula)
        for output, body in re.findall(r"^    pin \((\w+)\) \{\n(.*?)^    \}", cell, re.M | re.S):
            for block in re.findall(r"^      timing \(\) \{\n(.*?)^      \}", body, re.M | re.S):
                fields = dict(re.findall(r'^        (\w+) : "?([^";]+)"?;', block, re.M))
                if "timing_sense" not in fields:
                    continue
                key = (master, fields["related_pin"], output, fields.get("sdf_cond", ""))
                require(key not in table, f"Ambiguous timing sense {key}")
                table[key] = SENSE[fields["timing_sense"]]
    return table, functions


def truth_table(formula):
    """Read just the Boolean operators in this pinned library. Never execute Liberty."""
    expr = ast.parse(formula.translate(str.maketrans("!*+", "~&|")), mode="eval").body
    pins = sorted(set(re.findall(r"\w+", formula)))
    require(1 <= len(pins) <= 5, "Unsupported cell arity")

    def value(term, env):
        if isinstance(term, ast.Name):
            return env[term.id]
        if isinstance(term, ast.UnaryOp) and isinstance(term.op, ast.Invert):
            return 1 - value(term.operand, env)
        if isinstance(term, ast.BinOp):
            a, b = value(term.left, env), value(term.right, env)
            return {ast.BitOr: a | b, ast.BitAnd: a & b, ast.BitXor: a ^ b}[type(term.op)]
        raise ValueError("Unsupported cell function")

    return pins, {bits: value(expr, dict(zip(pins, bits))) for bits in itertools.product((0, 1), repeat=len(pins))}


def constant_pins(masters, wires, functions):
    """Propagate only tied inputs. Treat every register and primary input as free.
    Do not infer a constant or a false path from zero printed delay.
    """
    @cache
    def fixed(pin):
        if pin in wires:
            return fixed(wires[pin])
        if pin.endswith(("/L_HI", "/L_LO")):
            return int(pin.endswith("/L_HI"))
        if "/" not in pin or pin.endswith("/Q"):
            return None
        name, _ = pin.split("/")
        ports, table = functions[masters[name]]
        inputs = [fixed(name + "/" + k) for k in ports]
        if all(v is None for v in inputs):
            return None
        possible = {bit for row, bit in table.items()
                    if all(v is None or v == b for v, b in zip(inputs, row))}
        return possible.pop() if len(possible) == 1 else None

    result = {pin for pin in wires if fixed(pin) is not None}
    fixed.cache_clear()
    return result


def pair(text):
    a, b = PAIR.fullmatch(text).groups()
    return int(a.replace(".", "")), int(b.replace(".", ""))


def fixed_conditions(nonunate, masters, constants):
    """Check the side inputs of the conditional timing sets in the pinned Liberty."""
    sides = {("sg13cmos5l_mux2_1", "S", "X"): ("A0", "A1")}
    for kind, out in (("sg13cmos5l_xor2_1", "X"), ("sg13cmos5l_xnor2_1", "Y")):
        sides[kind, "A", out] = ("B",)
        sides[kind, "B", out] = ("A",)
    result = set()
    for src, dst in nonunate:
        cell, port = src.split("/")
        target, out = dst.split("/")
        key = masters[cell], port, out
        require(cell == target and key in sides, "Review unexpected non-unate arc")
        if all(cell + "/" + p in constants for p in sides[key]):
            result.add(src)
    return result


def wire_hull(mode, src, dst, edge, lo, hi, audit):
    """Round outward on the last D3-to-port wire only, and log both printed values.

    Limit inversions to one part per million AND 0.01 fs before derating.
    A path ends at this wire, so the widening cannot accumulate along it.
    """
    require(mode == "INTERCONNECT" and dst in OUTPUTS and src == f"pw_output_{OUTPUTS.index(dst)}_1/X"
            and edge in (0, 1) and 0 < lo - hi <= 10 and (lo - hi) * 1_000_000 <= hi,
            f"Reversed or negative propagation arc {src} -> {dst} ({lo}, {hi})")
    audit.append(dict(source=src, output=dst, edge=edge, early_as=lo, late_as=hi))
    return hi, lo


def directional_wire(mode, src, dst, edge, lo, hi, audit):
    """Alternate resistance only. Retain the two directional delays for direct replay.

    Restrict this to a final interconnect driven by a D3. The standard
    derates must already yield a nonempty interval. Recheck the source
    master and capture type after the full SDF instance inventory.
    """
    output = dst in OUTPUTS and src == f"pw_output_{OUTPUTS.index(dst)}_1/X"
    private = dst.endswith("/D") and re.fullmatch(r"pw_delay_\d+/X", src)
    require(mode == "INTERCONNECT" and (output or private) and edge in (0, 1)
            and 0 < hi < lo and lo * 95 <= hi * 105, "Unordered or nonterminal directional delay")
    audit.append(dict(source=src, output=dst, edge=edge, early_as=lo, late_as=hi, directional=True))
    return lo, hi


def arcs(text, library, functions, transitions, audit, *, alternate=False):
    """Use pin transitions as nodes. A clock pin is a sink in the clock
    tree and a separate virtual source in the data graph. Constant resets
    cannot launch data. Other constant nets are unreachable from a launch.
    """
    require(f'(DESIGN "{TOP}")' in text and '(TIMESCALE 1ns)' in text and
            '(DIVIDER /)' in text and '(SDFVERSION "3.0")' in text, "Unexpected SDF header")
    edges = defaultdict(list)
    apertures, registers, masters, wires = {}, set(), {}, {}
    condition = ""
    nonunate = set()
    count = 0
    for raw in text.replace(r"\.", ".").splitlines():
        line = raw.strip()
        if line.startswith("(CELLTYPE "):
            kind = line.split('"')[1]
        elif line.startswith("(INSTANCE "):
            name = line[10:-1]
            require(name and name not in masters, "Duplicate SDF cell")
            masters[name] = kind
            if kind == FF:
                registers.add(name)
        elif line.startswith("(COND "):
            require(not condition, "Nested SDF condition")
            condition = line[6:]
        elif line.startswith(("(HOLD ", "(SETUP ")):
            what, polarity, record = CHECK.fullmatch(line).groups()
            key = (name + "/D", int(polarity == "negedge"), what)
            require(kind == FF and key not in apertures, "Unexpected timing check")
            apertures[key] = pair(record)[int(what == "SETUP")] * 100
        elif line.startswith(("(IOPATH ", "(INTERCONNECT ")):
            count += 1
            mode, src, dst, rise, fall = EDGE.fullmatch(line).groups()
            if mode == "INTERCONNECT":
                require(kind == TOP and not condition and dst not in wires, "Unexpected wire condition")
                wires[dst] = src
                senses_here = (0,)
            elif kind == FF:
                require(dst == "Q" and src in ("RESET_B", "CLK") and not condition, "Unexpected FF arc")
                if src == "RESET_B":
                    continue
                src, dst = name + "/launch", name + "/Q"
                senses_here = (0,)
            else:
                senses_here = library[kind, src, dst, condition]
                src, dst = name + "/" + src, name + "/" + dst
                condition = ""
                if len(senses_here) > 1:
                    nonunate.add((src, dst))
            for edge, record in enumerate((rise, fall or rise)):
                lo, hi = pair(record)
                if not 0 <= lo <= hi:
                    tiny = dst in OUTPUTS and 0 < lo - hi <= 10 and (lo - hi) * 1_000_000 <= hi
                    convert = directional_wire if alternate and not tiny else wire_hull
                    lo, hi = convert(mode, src, dst, edge, lo, hi, audit)
                for invert in senses_here:
                    source = (src, 0 if src.endswith("/launch") else edge ^ invert)
                    edges[source].append(((dst, edge), lo * 95, hi * 105))
    require(len(registers) == 6039 and len(apertures) == 4 * len(registers)
            and count == text.count("(INTERCONNECT ") + text.count("(IOPATH ") and not condition,
            "Incomplete SDF graph")
    require(all(masters.get(item["source"].split("/")[0]) == "sg13cmos5l_dlygate4sd3_1"
                and (item["output"] in OUTPUTS or item["output"][:-2] in registers) for item in audit),
            "Expected a D3 driver and a terminal wire")
    constants = constant_pins(masters, wires, functions)
    if transitions:
        seen, active = read_edges(transitions, fixed_conditions(nonunate, masters, constants))
        require(nonunate and seen == nonunate, "Incomplete transition inventory")
        for src, dst in seen:
            for edge in (0, 1):
                key = src, edge
                require(all(v[0] == dst for v, _, _ in edges[key]), "Ambiguous output pin")
                edges[key] = [(target, lo, hi) for target in ((dst, 0), (dst, 1))
                              for lo, hi in active.get((key, target), ())]
    for pin in constants:
        for edge in (0, 1):
            edges.pop((pin, edge), None)
    return edges, registers, apertures, len(constants)


def order(edges, starts, clock=False):
    """Topological numbering restricted to the fanout of these launches."""
    queue = sorted(starts)
    indegree = dict.fromkeys(queue, 0)
    for v in queue:
        for dest, _, _ in edges.get(v, ()):
            if dest not in indegree:
                indegree[dest] = 0
                queue.append(dest)
            indegree[dest] += 1
    require(all(indegree[v] == 0 for v in starts), "Launch driven by data graph")
    if clock:
        require(max(indegree.values()) == 1, "Expected a clock tree")
    result = sorted(starts)
    for v in result:
        for dest, _, _ in edges.get(v, ()):
            indegree[dest] -= 1
            if indegree[dest] == 0:
                result.append(dest)
    require(len(result) == len(indegree), "Timing cycle")
    return {v: i + 1 for i, v in enumerate(result)}


def compile_case(sdf, lib, endpoints, out, transitions=None, vertices=None, *, verify=False,
                 clock_vertices=None, alternate=False):
    text = sdf.read_text()
    library, functions = senses(lib.read_text(), set(re.findall(r'\(CELLTYPE "(\w+)"\)', text)))
    audit = []
    edges, registers, times, fixed = arcs(text, library, functions, transitions, audit, alternate=alternate)
    require(all(item["output"] in endpoints for item in audit), "Unmeasured endpoint after D3")
    clocks = order(edges, {(CLOCK, 0)}, True)
    starts = {(n + "/launch", 0) for n in registers} | {(n, i) for n in PORTS for i in (0, 1)}
    data = order(edges, starts)
    if vertices is not None:
        vertices.update({v: k for k, v in data.items()})
    if clock_vertices is not None:
        clock_vertices.update({v: k for k, v in clocks.items()})
    require(not data.keys() & clocks.keys(), "Clock reaches data directly")
    n_arcs = 0
    with out.open("r" if verify else "x") as stream:
        def line(*fields):
            row = "\t".join(map(str, fields)) + "\n"
            if verify:
                require(stream.readline() == row, "Graph disagrees with rebuilt circuit")
            else:
                stream.write(row)
        line("graph", len(clocks) + 1, len(data) + 1, 20 * NS, NS // 4)
        line("c", 0, clocks[CLOCK, 0], 0, 0)
        for family, ids in (("c", clocks), ("a", data)):
            for v, i in ids.items():
                for dest, lo, hi in edges.get(v, ()):
                    line(family, i, ids[dest], lo, hi)
                    n_arcs += 1
        for v in sorted(starts):
            name = v[0]
            if name in PORTS:
                line("l", data[v], name, 0, 4 * NS)
            else:
                ff = name.removesuffix("/launch")
                line("l", data[v], ff + "/Q", clocks[ff + "/CLK", 0], 0)
        for pin in sorted(endpoints):
            for edge in (0, 1):
                if pin.endswith("/D"):
                    clk = clocks[pin[:-1] + "CLK", 0]
                    hold, setup = times[pin, edge, "HOLD"], times[pin, edge, "SETUP"]
                else:
                    clk, hold, setup = 0, -4 * NS, 4 * NS
                line("e", data[pin, edge], pin, edge, clk, hold, setup)
        if verify:
            require(not stream.read(1), "Unexpected rows after end of circuit")
    record = dict(clocks=len(clocks), vertices=len(data), edges=n_arcs, launches=len(starts),
                  constant_inputs=fixed, graph=digest(out))
    if hulls := [a for a in audit if not a.get("directional")]:
        record["output_wire_hulls"] = hulls
    if direct := [a for a in audit if a.get("directional")]:
        record["directional_terminal_wires"] = direct
    return record


def compare(lines, expected, tolerance_fs=10):
    """Measure error against OpenSTA. Report sign changes even inside the tolerance."""
    rows = defaultdict(dict)
    for line in lines.splitlines():
        pin, edge, h, launch, hc, s, setup_launch, sc, count = line.split("\t")
        require(edge in ("0", "1") and edge not in rows[pin] and int(count) > 0
                and min(int(hc), int(sc)) >= 0 and launch and setup_launch, "Invalid native result")
        rows[pin][edge] = int(h), launch, int(s), setup_launch, int(count)
    require(rows.keys() == expected.keys() and all(len(t) == 2 for t in rows.values()),
            "Different endpoints or missing transition")
    stats = dict(retained_scores=sum(v[4] for row in rows.values() for v in row.values()))
    details = {}
    for mode, ix in [("hold", 0), ("setup", 2)]:
        delta, slacks, changed, disagreements = {}, {}, [], []
        for pin, pair_rows in rows.items():
            worst = min(pair_rows.values(), key=lambda item: item[ix])
            slacks[pin] = worst[ix]
            target = expected[pin][1 + ix // 2]
            error = worst[ix] - target * FS
            delta[pin] = error
            if ix == 0 and worst[1] != expected[pin][0]:
                changed.append(pin)
            if (worst[ix] < 0) != (target < 0):
                disagreements.append(pin)
            if abs(error) > tolerance_fs * FS or pin in disagreements or pin in changed:
                details.setdefault(pin, {})[mode] = dict(delta_fs=error / FS, native_start=worst[ix + 1],
                                                         reference_fs=target)
        stats[mode] = dict(worst_fs=min(slacks.values()) / FS,
                           min_delta_fs=min(delta.values()) / FS, max_delta_fs=max(delta.values()) / FS,
                           outside_tolerance=sum(abs(v) > tolerance_fs * FS for v in delta.values()),
                           negative=sum(v < 0 for v in slacks.values()), sign_changes=disagreements)
        if ix == 0:
            stats[mode]["launch_changes"] = changed
    return stats, details


def inputs(directory, review):
    """Join each SDF to a measured log and the Liberty used by that task."""
    plan = read_json(directory / "inputs/plan.json")
    tm.check_plan(plan, True)
    report = read_json(review / "report.json")
    reference = report["schema"] == "pinwheel.timing-reference.v1"
    matrix_hash = report.get("matrix_sha256")
    if reference:
        require(report["matrix_sha256"] == tc.FROZEN_MATRIX and directory == review, "Not the reference run")
        tm.validate_files(directory, report["plan_sha256"])
        hashes = report["sdf"]
    elif report["schema"] == "pinwheel.timing-resistance.v2":
        # The resistance experiment keeps its second set of timing files
        # under its own directory. Never substitute the primary arc dump.
        require(directory == review / "timing", "Wrong resistance timing directory")
        file_record(review, "checks.json", report["checks"])
        file_record(review / "extraction", "receipt.json", report["extraction"])
        receipt = read_json(review / "extraction/receipt.json")
        verified = tm.validate_files(directory, report["plan"])
        require(verified == plan and plan["inputs"]["/work/implemented.v"] ==
                receipt["route"]["hashes"]["implemented.v"]
                and (directory / "inputs/alternate.tcl").read_text() == tm.probe(),
                "Different resistance timing inputs")
        for model in tc.RC:
            file_record(directory / "inputs", model + ".spef", receipt["models"][model]["extracted_sha256"])
        checks = read_json(review / "checks.json")
        hashes = {k: data["sdf_sha256"] for k, data in checks.items() if k.startswith("stock-")}
        matrix_hash = report["after"]
    else:
        require(report["schema"] == "pinwheel.timing-derivative.v1" and report["attempt"] == directory.parent.name,
                "Wrong derivative review")
        info = read_json(directory / "inputs.json")
        tm.validate_files(directory, info["plan_sha256"])
        file_record(review, "checks.json", report["evidence"]["checks.json"])
        checks = read_json(review / "checks.json")
        hashes = {k: data["sdf_sha256"] for k, data in checks.items() if k.startswith("stock-")}
    require(hashes.keys() == {"stock-" + name for name in tc.CORNERS}, "Unexpected SDF inventory")
    matrix = {}
    for task in plan["tasks"]:
        name = task["name"]
        if not reference:
            file_record(directory / "results", name + ".log", checks[name]["log_sha256"])
        matrix[name] = tc.read_case((directory / "results" / (name + ".log")).read_text())
    require(tc.matrix_hash(matrix) == matrix_hash, "Different measurement matrix")
    for key, sha in hashes.items():
        file_record(directory / "results", key + ".sdf", sha)
    return matrix, hashes


def evaluate(solver, graph, exhaustive=False, pins=()):
    start = time.monotonic()
    extra = ["--exhaustive"] if exhaustive else []
    result = subprocess.run([str(solver), *extra, str(graph), *pins], cwd=ROOT, check=True, text=True,
                            capture_output=True)
    return result.stdout, time.monotonic() - start, result.stderr


def paths(text, vertices, pins, results):
    """Decode a Lean path, check continuity and rescore it using integer arithmetic."""
    expected = {}
    for line in results.splitlines():
        pin, edge, h, hl, hc, s, sl, sc, _ = line.split("\t")
        if pin in pins:
            expected[pin, int(edge), "hold"] = hl, int(h), int(hc)
            expected[pin, int(edge), "setup"] = sl, int(s), int(sc)
    require(len(expected) == 4 * len(pins), "Unknown trace endpoint")
    traces, row = [], None
    for line in text.splitlines():
        kind, *fields = line.split("\t")
        if kind == "path":
            require(row is None, "Interrupted trajectory")
            pin, edge, mode, launch, slack, credit, offset, v = fields
            require(vertices.get(int(v)) == (pin, int(edge)) and (pin, int(edge), mode) in expected and
                    expected.pop((pin, int(edge), mode)) == (launch, int(slack), int(credit)),
                    "Path differs from replay")
            row = dict(pin=pin, edge=int(edge), mode=mode, launch=launch, slack_fs=int(slack) / FS,
                       correction_fs=int(credit) / FS, offset_fs=int(offset) / FS, steps=[])
            traces.append(row)
            current, total = 0, int(offset) + int(credit)
            continue
        require(row and kind == "arc", "Unexpected path record")
        src, dst, lo, hi = map(int, fields)
        require(current == src < dst <= int(v) and dst in vertices and lo <= hi, "Discontinuous path")
        target, polarity = vertices[dst]
        if not src:
            require(target in (launch, launch.removesuffix("/Q") + "/launch"), "Different launch")
        delay = lo if mode == "hold" else hi
        total += delay if mode == "hold" else -delay
        row["steps"].append(dict(target=target, edge=polarity, delay_fs=delay / FS))
        current = dst
        if dst == int(v):
            require(total == int(slack), "Wrong accumulated path delay")
            row = None
    require(row is None and not expected, "Incomplete trace")
    return traces


def same_extrema(actual, exhaustive):
    def values(text):
        return [row.rsplit("\t", 1)[0] for row in text.splitlines()]
    require(values(actual) == values(exhaustive), "Launch, clock correction or extrema differ after pruning")


def replay(work, review, out, corner=None, sidecar=None, audit=False, trace=(), worst=0):
    matrix, hashes = inputs(work, review)
    alternate = read_json(review / "report.json")["schema"] == "pinwheel.timing-resistance.v2"
    if sidecar:
        require(sidecar.resolve() == sidecar and sidecar.parent == tc.BASE, "Invalid transition directory")
        raw = read_json(sidecar / "report.json")
        require(raw["schema"] == TRANSITION_SCHEMA and raw["matrix_sha256"] == tc.matrix_hash(matrix),
                "Different chip or timing matrix")
        validate_transitions(sidecar, raw["plan"], work, raw["cases"])
    subprocess.run(["lake", "build", "timing_graph"], cwd=ROOT, check=True)
    solver = ROOT / ".lake/build/bin/timing_graph"
    cases = {}
    for key in sorted(hashes):
        if corner and key != "stock-" + corner:
            continue
        print("Compiling", key, flush=True)
        case = out / key
        case.mkdir()
        lib = work / "inputs" / ("sg13cmos5l_stdcell_" + key.split("nom_")[1] + ".lib")
        start = time.monotonic()
        graph = case / "graph.tsv"
        transitions = None
        if sidecar:
            correction = raw["cases"][key]
            require(correction["sdf"] == hashes[key], "Transition data refer to another SDF")
            file_record(sidecar / "results", key + ".edges", correction["edges"])
            file_record(sidecar / "results", key + ".log", correction["log"])
            transitions = sidecar / "results" / (key + ".edges")
        pins = set(trace)
        for ix in (1, 2):
            pins.update(sorted(matrix[key], key=lambda p: (matrix[key][p][ix], p))[:worst])
        require(pins <= matrix[key].keys(), "Unknown pin")
        vertices = {} if pins else None
        metadata = compile_case(work / "results" / (key + ".sdf"), lib, matrix[key], graph, transitions, vertices,
                                alternate=alternate)
        metadata["transitions"] = digest(transitions) if transitions else None
        compiled = time.monotonic()
        result, seconds, events = evaluate(solver, graph, pins=sorted(pins))
        (case / "replay.tsv").write_text(result)
        if pins:
            write(case / "paths.json", paths(events, vertices, pins, result))
            metadata["paths"] = digest(case / "paths.json")
        if audit:
            exhaustive, duration, _ = evaluate(solver, graph, exhaustive=True)
            (case / "exhaustive.tsv").write_text(exhaustive)
            same_extrema(result, exhaustive)
            metadata.update(exhaustive_seconds=duration, exhaustive=digest(case / "exhaustive.tsv"))
        stats, details = compare(result, matrix[key])
        write(case / "differences.json", details)
        cases[key] = dict(**stats, **metadata, sdf=hashes[key], liberty=digest(lib),
                          replay=digest(case / "replay.tsv"), differences=digest(case / "differences.json"),
                          compile_seconds=compiled - start, lean_seconds=seconds)
        print(key, *(f"{mode}: {stats[mode]['negative']} < 0, {stats[mode]['outside_tolerance']} outside 10 fs,"
                     f" {len(stats[mode]['sign_changes'])} sign changes" for mode in ("hold", "setup")), flush=True)
    write(out / "report.json", dict(schema="pinwheel.timing-graph.v1", measurement=digest(review / "report.json"),
                                     matrix_sha256=tc.matrix_hash(matrix), cases=cases, diagnostic_tolerance_fs=10,
                                     solver=digest(solver), source=digest(Path(__file__)), qualified_timing=False))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--attempt", required=True, help="Reference or route tag")
    parser.add_argument("--review", help="Derivative review tag. Omit for a frozen reference")
    parser.add_argument("--transitions", help="Supplement SDF with transition-specific cell delays")
    parser.add_argument("--audit", action="store_true", help="Also run an exhaustive traversal per launch")
    parser.add_argument("--trace", action="append", default=[], help="Trace both extrema and transitions on this pin")
    parser.add_argument("--worst", type=int, default=0, help="Also trace N worst hold and setup endpoints per case")
    parser.add_argument("--corner", choices=tc.CORNERS, help="One corner for rapid local diagnosis")
    args = parser.parse_args()
    work = tc.BASE / args.attempt
    review = tc.BASE / args.review if args.review else work
    for path in (work, review):
        require(path.resolve() == path and path.parent == tc.BASE, "Invalid replay directory")
    require(0 <= args.worst <= 100, "Choose between 0 and 100 paths per mode")
    replay(work / "timing" if args.review else work, review, tc.fresh(args.tag), args.corner,
           tc.BASE / args.transitions if args.transitions else None, args.audit, args.trace, args.worst)
