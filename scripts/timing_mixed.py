"""Mix the three extraction models independently on each timing arc.

Keep one PVT per graph, an identical pin and transition inventory, and
one common launch/capture clock prefix. This is a deliberately stronger
fixed-delay stress than selecting a complete MIN, TYP or MAX network.
It cannot quantify process variation or show physical attainability.
"""
import argparse
from collections import Counter
import hashlib
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_cut as cut
import timing_derate as td
import timing_graph as tg
import timing_parent as tp
import timing_proof as proof
import timing_spillover as pair

BENCHMARKS = {
    "aperture": "5589f684bfd2f01f92d4aa46ae5d5f918c1fd8c01e62067fdc9a22775165960a",
    "drive": "ae62800722155a333cb96ebb30ccb925387328f2d7e6afc9c7a560ce3ba198cb",
    "shield": "b36030197ec0711596bbd55116736dbd792d9645c4b9073599aaaffa16c2fa85",
    "widen": "2863f37c3063d6c6d004ffaf8fba133058617f56ea29fe7bf4cdd8edba3771df",
    "skew": "8a04dc0eb8eeeb26e8bf5e5c8357c716c6ca7c1f709f26ca81095bd8ef2a0af0",
    "guard": "45aa5a35c64a1d1ce584abf0e05d1e83eeffe4a30fcf8af32353e6ac422e8b16",
}


def benchmark(name):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    filename = name + "-mixed.tsv"
    file_record(folder, filename, BENCHMARKS[name])
    text = (folder / filename).read_text()
    match_models(parse(text), cut.parse(cut.benchmark(name)))
    return text


def match_models(rows, singles):
    """Every saved intact reference must be the tightest of the three original graphs."""
    for (rate, pvt, src, dst, index), (_, original, _, _) in rows.items():
        reference = min(singles[rate, model + "-" + pvt, src, dst][index] for model in tc.RC)
        require(reference == original, "Different complete-model reference")


def parse(text):
    rows = {}
    endpoints = set(cap.pin_names())
    starts = {p[:-1] + "Q" for p in endpoints if p.endswith("/D")}
    for line in text.splitlines():
        rate, pvt, src, dst, mode, bound, original, target, start = line.split("\t")
        pin, edge = target.rsplit("@", 1)
        key = int(rate), pvt, src, dst, int(mode)
        require(key not in rows and key[0] in cut.RATES and pvt in tc.PVT and (src, dst) in tb.COUNTS
                and mode in ("0", "1") and edge in ("0", "1") and pin in endpoints
                and (dst == "register") == pin.endswith("/D")
                and (start in starts if src == "internal" else start == src), "Invalid mixed timing class")
        require(int(bound) <= int(original), "Missed a controlling model")
        rows[key] = int(bound), int(original), target, start
    rates = {k[0] for k in rows}
    require(5 in rates and len(rows) == len(rates) * len(tc.PVT) * len(tb.COUNTS) * 2, "Incomplete envelope")
    return rows


def limits(rows, rate):
    return tuple(min(v for k, v in rows.items() if k[0] == rate and k[-1] == mode) for mode in (0, 1))


def certify(rows, rate):
    """Arrival shifts are already charged. Vary only the common clock parameters."""
    hold, setup = limits(rows, rate)
    peak = 250 * tb.PS + hold[0]
    floor = 19750 * tb.PS - setup[0]
    items = []
    for pvt in tc.PVT:
        for src, dst in sorted(tb.COUNTS):
            h, s = (rows[rate, pvt, src, dst, i][0] for i in (0, 1))
            kind = f"⟨{str(src != 'internal').lower()}, {str(dst == 'port').lower()}⟩"
            items.append(f"⟨{kind}, ⟨{h}, {s}⟩⟩")
    proof.verify(lambda bound: proof.program(items, tb.STOCK, bound, floor), peak)
    return peak, floor


def summary(text, *, fast=False):
    rows = parse(text)
    for rate in sorted({key[0] for key in rows}):
        h, s = limits(rows, rate)
        print(f"{rate}% mixed arc bounds in ps   hold {h[0] / tb.PS:+.8f} {h[3]} -> {h[2]}   "
              f"setup {s[0] / tb.PS:+.8f} {s[3]} -> {s[2]}")
        if not fast:
            hi, lo = certify(rows, rate)
            print(f"Kernel checked U + G ≤ {hi / tb.PS:.8f}, P − U − G ≥ {lo / tb.PS:.8f} ps")


def envelope(sources):
    require(len(sources) == len(tc.RC), "Expected one graph for each wire model")
    return hull(sources)


def hull(sources):
    """Also charge the largest check value on each endpoint and polarity."""
    require(len(sources) >= 2, "Expected multiple wire models")
    lines = []
    for rows in zip(*(raw.splitlines() for raw in sources), strict=True):
        first = rows[0]
        if first.startswith(("a\t", "c\t", "e\t")):
            parts = [line.rsplit("\t", 2) for line in rows]
            prefix = parts[0][0]
            require(all(p == prefix for p, _, _ in parts), "Incompatible timing edges or endpoints")
            low = (max if first.startswith("e") else min)(int(x) for _, x, _ in parts)
            high = max(int(y) for _, _, y in parts)
            lines.append(f"{prefix}\t{low}\t{high}\n")
        else:
            require(first.startswith(("graph\t", "l\t")) and len(set(rows)) == 1, "Different clock or launches")
            lines.append(first + "\n")
    return "".join(lines)


def combine(case, pvt):
    files = []
    for model in tc.RC:
        raw, clocks, data, ends = pair.circuit(case, "stock-" + model + "-" + pvt)
        if not files:
            identity = clocks, data, ends
        require((clocks, data, ends) == identity, "Wire models do not share the same transition identifiers")
        files.append(raw)
    return envelope(files), ends


def scores(text, changes):
    """Minimize before rounding toward negative infinity to whole fs."""
    values = {}
    for line in text.splitlines():
        src, dst, pin, edge, h, hs, s, ss = line.split("\t")
        a, b = changes[src, dst]
        hold, setup = (int(h) + a, hs, edge), (int(s) + b, ss, edge)
        x, y = values.get(pin, (hold, setup))
        values[pin] = min(hold, x), min(setup, y)
    return {p: (x[1], x[0] // tg.FS, y[0] // tg.FS) for p, (x, y) in values.items()}


def test_graph(raw, pins, pvt, rate, paths, singles, *, partitions=None):
    graph = td.reweight(raw, rate)
    run = subprocess.run([tb.SOLVER, "--partition", "/dev/stdin"], input=graph, text=True,
                         capture_output=True, check=True, timeout=300)
    tb.project(run.stdout, run.stderr, pins, [])
    groups = tb.unpack(run.stderr)
    changes = {k: cut.adjust(paths, "MIN-" + pvt, k) for k in tb.COUNTS}
    rows = []
    for key in sorted(groups):
        for i, (value, pin, start) in enumerate(groups[key]):
            slack = value + changes[key][i]
            base = min(singles[rate, m + "-" + pvt, *key][i] for m in tc.RC)
            require(slack <= base, "Arc enclosure missed a complete model")
            rows.append("\t".join(map(str, (rate, pvt, *key, i, slack, base, pin, start))))
    if partitions is not None and rate == 5:
        require(pvt not in partitions, "Repeated mixed partition")
        partitions[pvt] = run.stdout, changes
    result = scores(run.stdout, changes)
    return rows, result, hashlib.sha256(graph.encode()).hexdigest()


def measure(folder, out, create, rates):
    case = pair.source(folder)
    paths = tp.checked(read_json(case[2][-1] / "prediction.json")["paths"])
    table, graphs, files, summary = [], {}, {}, {}
    solver = digest(tb.SOLVER)
    matrices = {rate: {} for rate in rates}
    for pvt in tc.PVT:
        raw, pins = combine(case, pvt)
        for rate in rates:
            key = f"{rate}-{pvt}"
            lines, values, graphs[key] = test_graph(raw, pins, pvt, rate, paths, case[3])
            matrices[rate][pvt] = values
            table.extend(lines)
            print(key, tc.summarize({key: values}), flush=True)
    require(solver == digest(tb.SOLVER), "Graph solver changed")
    files["limits.tsv"] = "\n".join(table) + "\n"
    for rate, matrix in matrices.items():
        points = {p: tuple(min(m[p][i] for m in matrix.values()) for i in (1, 2)) for p in pins}
        files[f"pins-{rate}.tsv"] = cap.pack(points)
        summary[str(rate)] = tc.summarize(matrix)
    for name, content in files.items():
        path = out / name
        if create:
            path.write_text(content)
        require(path.read_text() == content, "Different mixed timing table")
    record = dict(schema="pinwheel.timing-mixed.v1", cut=folder.name, attempt=case[0].name,
                  source=digest(folder / "report.json"), solver=solver, graphs=graphs, summaries=summary,
                  artifacts={name: digest(out / name) for name in files}, qualified_timing=False)
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Different mixed timing result")
    return matrices


def show(points, guard):
    regs = {p: v for p, v in points.items() if p.endswith("/D")}
    print("Register catalogue and ideal limits in fs", cap.bounds(regs))
    choices = cap.native(regs, guard)
    print("Private register menu", guard, "fs", dict(Counter(choices.values())))
    for pin, op in choices.items():
        if op == "none":
            print("No fit", pin, points[pin])
    print("Unchanged output limit (fs)", min((min(v), p) for p, v in points.items() if p not in regs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--benchmark", choices=BENCHMARKS)
    source.add_argument("--cut", help="Completed timing_cut experiment")
    parser.add_argument("--tag")
    parser.add_argument("--guard-fs", type=int, default=5000)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--six", action="store_true", help="Also test 6 percent derating")
    args = parser.parse_args()
    if args.benchmark:
        require(not (args.tag or args.recheck or args.six) and args.guard_fs == 5000, "No local runs with a benchmark")
        summary(benchmark(args.benchmark))
    else:
        require(args.tag and args.guard_fs >= 0, "Supply a tag and a nonnegative guard")
        dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        measure(tb.directory(args.cut), dest, not args.recheck, (5, 6) if args.six else (5,))
        summary((dest / "limits.tsv").read_text())
        show(cap.unpack((dest / "pins-5.tsv").read_text()), args.guard_fs)
