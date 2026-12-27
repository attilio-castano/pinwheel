"""Audit the effects of a two-buffer edit on the full paired timing graph.

Require a bijection of transition vertices, launches and endpoints. Use
the min early and max late delay for each pair of adjacent vertices in
each graph. Independent polarities can choose different parallel arcs.
No path needs to have stayed critical. Delay units are 0.01 attoseconds.
"""
import argparse
import hashlib
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as capacity
import timing_closure as tc
import timing_cut as cut
import timing_derate as td
import timing_graph as tg


# Parent cut and digest of the score changes on this specific child.
BENCHMARKS = {
    "drive": ("aperture", "cb2c044e22b5aa0bbc6f6b82af21d89d590e1071eb97dd1144d81abc12dec8ff"),
}


def benchmark(name):
    parent, sha = BENCHMARKS[name]
    root = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    path = name + "-paired.tsv"
    file_record(root, path, sha)
    return check((root / path).read_text(), cut.parse(cut.benchmark(parent)), cut.parse(cut.benchmark(name)))


def renumber(before, after):
    """Pair endpoints by physical pin name and edge, never by file position."""
    indices = {value: key for key, value in before.items()}
    require(len(before) == len(indices) == len(after) and indices.keys() == set(after.values()),
            "Different timing vertices")
    return {0: 0, **{i: indices[v] for i, v in after.items()}}


def read(raw, clocks, data):
    arcs, shifts, starts, sinks = {}, {}, {}, {}
    header, *body = raw.splitlines()
    require(header == f"graph\t{len(clocks)}\t{len(data)}\t{20 * tg.NS}\t{tg.NS // 4}", "Different chip budget")
    for line in body:
        kind, a, b, *rest = line.split("\t")
        if kind == "a":
            arc = data[int(a)], data[int(b)]
            x, y = map(int, rest)
            old, high, count = arcs.get(arc, (x, y, 0))
            require(arc[0] < arc[1] and x <= y, "Misordered data path")
            arcs[arc] = min(old, x), max(high, y), count + 1
        elif kind == "c":
            arc = clocks[int(a)], clocks[int(b)]
            require(arc[0] < arc[1] and arc not in shifts, "Misordered or repeated clock arc")
            shifts[arc] = tuple(map(int, rest))
        elif kind == "l":
            vertex = data[int(a)]
            clk, offset = map(int, rest)
            require(vertex not in starts and offset == (0 if clk else 4 * tg.NS), "Changed launch")
            starts[vertex] = b, clocks[clk], offset
        else:
            edge, clk, hold, setup = map(int, rest)
            key = data[int(a)], b, edge, clocks[clk]
            require(kind == "e" and key not in sinks, "Repeated or unexpected endpoint")
            sinks[key] = hold, setup
    return header, shifts, arcs, starts, sinks


def delta(old, new, pins, early, late):
    """Prepare the signed graph for the native stock partition operation.

    Undo stock constants after the run. A common late potential at all
    sinks also preserves the fixed output checks. Shared clock changes
    cancel before the signed bounds on the two suffixes are charged.
    """
    header, clock, arcs, starts, sinks = old
    other, changes, pairs, launches, ends = new
    require(header == other and starts == launches and sinks.keys() == ends.keys()
            and clock.keys() == changes.keys() and arcs.keys() == pairs.keys(), "Changed topology")
    require(len(set(pins)) == len(pins) and set(pins) <= arcs.keys(), "Missing or repeated selected arc")
    lines = [header]
    for (a, b), (x, y) in sorted(clock.items()):
        u, v = changes[a, b]
        lo, hi = sorted((u - x, v - y))
        lines.append(f"c\t{a}\t{b}\t{lo}\t{hi}")
    potential = dict.fromkeys(starts, 0)
    scores = []
    for (a, b), (x, y, n) in sorted(arcs.items()):
        u, v, m = pairs[a, b]
        require(m == n and b not in starts and a in potential, "Missing path or changed multiplicity")
        selected = (a, b) in pins
        lo = u - x + (early if selected else 0)
        hi = v - y + (late if selected else 0)
        potential[b] = max(potential.get(b, 0), potential[a] + lo - hi)
        scores.append((a, b, lo, hi))
    terminals = {p for p, _, _, _ in sinks}
    require(terminals <= potential.keys() and not terminals & starts.keys(), "Wrong sink coverage")
    common = max(potential[p] for p in terminals)
    potential.update(dict.fromkeys(terminals, common))
    for a, b, lo, hi in scores:
        late_delta = hi + potential[b] - potential[a]
        require(a not in terminals and lo <= late_delta, "Inconsistent potential")
        lines.append(f"a\t{a}\t{b}\t{lo}\t{late_delta}")
    for a, (name, clk, offset) in starts.items():
        lines.append(f"l\t{a}\t{name}\t{clk}\t{offset}")
    for (p, name, edge, clk), (h, s) in sinks.items():
        u, v = ends[p, name, edge, clk]
        if not clk:
            require((h, s) == (u, v) == (-4 * tg.NS, 4 * tg.NS), "Changed output checks")
        else:
            h, s = u - h, v - s
        lines.append(f"e\t{p}\t{name}\t{edge}\t{clk}\t{h}\t{s}")
    return "\n".join(lines) + "\n", common


def paired_result(before, after, rate, corner, old, new, pins, endpoints):
    """Compare a certified cut forecast with the new minima for each launch class."""
    early, late = 200 * tb.PS, 120 * tb.PS if corner.endswith(tc.PVT[1]) else 0
    raw, potential = delta(old, new, pins, early, late)
    run = subprocess.run([tb.SOLVER, "--partition", "/dev/stdin"], input=raw, text=True,
                         capture_output=True, check=True, timeout=120)
    tb.project(run.stdout, run.stderr, endpoints, [])
    differences = tb.unpack(run.stderr)
    lines = []
    for group in sorted(tb.COUNTS):
        key = rate, corner, *group
        shift = tb.changes((0,) * 6, group)
        projected = cut.room(before[key], 0, early, late)
        actual = after[key][:2]
        for i, (mode, (raw_bound, pin, start)) in enumerate(zip(("hold", "setup"), differences[group], strict=True)):
            lower = raw_bound + shift[i] + i * potential
            upper = actual[i] - projected[i]
            require(lower <= upper, "Paired path bound exceeds the observed change")
            lines.append("\t".join(map(str, (*key, mode, lower, upper, projected[i], actual[i], start, pin))))
    meta = dict(sha256=hashlib.sha256(raw.encode()).hexdigest(), potential=potential, edges=len(old[2]))
    return lines, meta


def source(folder):
    info = read_json(folder / "report.json")
    work = tb.directory(info["attempt"])
    refs = [tb.directory(tag) for tag in info["inputs"]]
    # Reconstruct both ordinary and probed cases and recheck their Lean certificates.
    table = cut.experiment(folder, work, refs, False)
    return work, info, refs, cut.parse(table)


def circuit(case, key, *, alternate=False):
    work, _, (review, graphs, transitions, _, _), _ = case
    base = work / "timing"
    library = base / "inputs" / ("sg13cmos5l_stdcell_" + key.split("nom_")[1] + ".lib")
    path = graphs / key / "graph.tsv"
    pins = tc.read_case((base / "results" / (key + ".log")).read_text())
    sdf = base / "results" / (key + ".sdf")
    arcs = transitions / "results" / (key + ".edges")
    vertices, clocks = {}, {}
    built = tg.compile_case(sdf, library, pins, path, arcs, vertices, verify=True, clock_vertices=clocks,
                            alternate=alternate)
    record = read_json(graphs / "report.json")
    require(record["measurement"] == digest(review / "report.json") and
            built["graph"] == record["cases"][key]["graph"], "Changed graph")
    for field in ("output_wire_hulls", "directional_terminal_wires"):
        require(record["cases"][key].get(field) == built.get(field), "Different terminal wire observations")
    return path.read_text(), clocks, vertices, set(pins)


def experiment(parent, child, out, create):
    a, b = source(parent), source(child)
    old, new = a[0], b[0]
    request = read_json(new / "request.json")
    require(request["parent"] == old.name and request["parent_odb_sha256"] == digest(old / "route/design.odb")
            and request["resize_screen"] == dict(tag=parent.name, sha256=digest(parent / "report.json"),
                                                cells=list(cut.CELLS)), "Unrelated resize")
    rows, info = [], {}
    solver = digest(tb.SOLVER)
    for corner in tc.CORNERS:
        key = "stock-" + corner
        raw, clocks, data, ends = circuit(a, key)
        updated, new_clk, new_data, new_ends = circuit(b, key)
        require(ends == new_ends, "Changed constraints")
        cm, dm = renumber(clocks, new_clk), renumber(data, new_data)
        for rate in cut.RATES:
            label = str(rate) + "-" + corner
            x = read(td.reweight(raw, rate), renumber(clocks, clocks), renumber(data, data))
            y = read(td.reweight(updated, rate), cm, dm)
            pins = [tuple(p) for p in a[1]["cases"][label]["pins"]]
            require(pins == [(dm[i], dm[j]) for i, j in b[1]["cases"][label]["pins"]], "Moved selection")
            result, info[label] = paired_result(a[3], b[3], rate, corner, x, y, pins, ends)
            rows.extend(result)
            print(label, info[label]["edges"], "paired data edges", flush=True)
            del x, y
    require(solver == digest(tb.SOLVER), "Solver changed")
    text = "\n".join(rows) + "\n"
    checked = check(text, a[3], b[3])
    path = out / "paired.tsv"
    if create:
        path.write_text(text)
    require(path.read_text() == text, "Different change estimates")
    report = dict(schema="pinwheel.timing-spillover.v1", old=old.name, new=new.name, solver=solver,
                  early_loss_ps=200, slow_gain_ps=120, cases=info, qualified_timing=False,
                  evidence={f.name: digest(f / "report.json") for f in (parent, child)},
                  artifacts={path.name: digest(path)})
    if create:
        write(out / "report.json", report)
    require(report == read_json(out / "report.json"), "Changed pairing or measurement")
    return checked


def check(text, before, after):
    """Reconcile every prediction and actual class score, including their signs."""
    require(before.keys() == after.keys(), "Mismatched cut rows")
    checked = {}
    endpoints = set(capacity.pin_names())
    launches = {p[:-1] + "Q" for p in endpoints if p.endswith("/D")}
    for line in text.splitlines():
        rate, corner, src, dst, mode, low, high, predicted, actual, start, pin = line.split("\t")
        key = int(rate), corner, src, dst
        index = key, mode
        require(key in before and mode in ("hold", "setup") and index not in checked, "Unexpected paired row")
        name, edge = pin.rsplit("@", 1)
        require(name in endpoints and edge in ("0", "1") and (dst == "register") == name.endswith("/D")
                and (start in launches if src == "internal" else start == src), "Wrong paired witness")
        low, high, predicted, actual = map(int, (low, high, predicted, actual))
        i = int(mode == "setup")
        late = 120 * tb.PS if corner.endswith(tc.PVT[1]) else 0
        require(predicted == cut.room(before[key], 0, 200 * tb.PS, late)[i] and actual == after[key][i]
                and low <= high == actual - predicted, "Inconsistent change or bound")
        checked[index] = low, high, predicted, actual, start, pin
    require(len(checked) == 2 * len(before), "Missing paired result")
    return checked


def summarize(rows):
    stats = {}
    for rate in cut.RATES:
        for mode in ("hold", "setup"):
            values = [v for (k, op), v in rows.items() if k[0] == rate and op == mode]
            proven = sum(v[0] >= 0 for v in values)
            disproven = sum(v[1] < 0 for v in values)
            residual = min(v[0] for v in values)
            change = min(v[1] for v in values)
            after = min(v[3] for v in values)
            stats[rate, mode] = proven, disproven, len(values) - proven - disproven, residual, change, after
    return stats


def show(rows):
    print("Path hypothesis by class. The interval bounds the worst change relative to the forecast.")
    for (rate, mode), (safe, lost, unclear, lo, hi, slack) in summarize(rows).items():
        print(f"{rate}% {mode:5}   bounded {safe}, refuted {lost}, unresolved {unclear}"
              f"   [{lo / tb.PS:.8f}, {hi / tb.PS:.8f}] ps   actual minimum {slack / tb.PS:.8f} ps")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--before", required=True, help="Parent cut experiment")
    parser.add_argument("--after", required=True, help="Recomputed cut on the resized layout")
    parser.add_argument("--tag", required=True)
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    folder = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
    parent, child = tb.directory(args.before), tb.directory(args.after)
    show(experiment(parent, child, folder, not args.recheck))
