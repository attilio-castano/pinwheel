"""Check two opposing hold paths on the actual clock leaves.

Compare the same rising D paths on each fast network and on the more
pessimistic independently mixed model. A common adjustment on a leaf
cannot change this pair's total. All other timing changes stay fixed.
"""
import argparse
import hashlib
import json
import re
import subprocess

from streaming_8x4_e982_fanout_trial import def_nets, terminals
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_graph as tg
import timing_mixed as mix
import timing_proof as proof
import timing_readback as tr
import timing_spillover as pair

PATHS = (("engine.frontend._1435_/Q", tc.CRC, 112, 114),
         ("engine.frontend._1247_/Q", "engine.frontend._0493_/D", 114, 112))
MODELS = (*tc.RC, "mixed")
BENCHMARKS = {
    "drive": "300325f65a6f6b1ec96a28e8ec4134acecb1fdccd486fd6d388dfdb3d50f1545",
    "shield": "1633de545269b1b787e57ff9df6224b96dfb832540a021e92b374ff45b2ac3a9",
    "widen": "ee266d142fa704a1aede48d2df5dbabe4b5243aac7f7877a31f252e5ed6eecc3",
    "skew": "51396ade0bfc66c2bc1c4aef42dbfd49a67ed1e17d5684759c018257e1fff6b4",
    "guard": "9c2882cd395daea62e216bd5671dd03639bdfbc4b1ca6dd7cdfa7cba219971b4",
}


def clock_leaves(work, review):
    route = work / "route"
    hashes = read_json(review / "report.json")["route"]["hashes"]
    for file in ("implemented.v", "design.def"):
        file_record(route, file, hashes[file])
    cells, _ = tr.statements((route / "implemented.v").read_text())
    nets = def_nets((route / "design.def").read_bytes())[-1]
    clocks = {}
    for name, (kind, body) in cells.items():
        if kind != tg.FF:
            continue
        match, = re.findall(r"\.CLK\((\w+)\)", body)
        require(b"+ USE CLOCK" in nets[match] and (name, "CLK") in terminals(nets[match]),
                "Clock mismatch between DEF and gates")
        clocks[name] = match
    require(len(clocks) == 6039, "Incomplete clock inventory")
    for start, end, a, b in PATHS:
        for pin, leaf in ((start, a), (end, b)):
            require(clocks[pin[:-2]] == f"clknet_leaf_{leaf}_clk", "Moved hold path to another clock branch")
    return clocks


def branches(output, clocks):
    """Use attained internal minima. Absence of a bad pair does not prove feasibility."""
    result = {}
    for line in output.splitlines():
        src, dst, pin, edge, h, q, _, _ = line.split("\t")
        if (src, dst) == ("internal", "register"):
            key = clocks[q[:-2]], clocks[pin[:-2]]
            point = int(h), q, pin, int(edge)
            result[key] = min(result.get(key, point), point)
    return sorted((v[0] + result[b, a][0], a, b, v, result[b, a])
                  for (a, b), v in result.items() if a < b and (b, a) in result)


def paths(raw):
    """Independent shortest data path from each chosen Q. Cancel common clock edges by identity."""
    frames = raw.splitlines()
    kind, _, _, period, uncertainty = frames[0].split("\t")
    require(kind == "graph" and int(period) == 20 * tg.NS and int(uncertainty) == 250 * tb.PS, "Wrong clock")
    clocks, launches, captures = {}, {}, {}
    for row in frames[1:]:
        if row.startswith("a\t"):
            continue
        code, vertex, name, *rest = row.split("\t")
        if code == "c":
            clocks[name] = vertex, int(rest[0]), int(rest[1])
        elif code == "l" and name.endswith("/Q"):
            require(name not in launches and int(rest[1]) == 0, "Ambiguous or shifted register launch")
            launches[name] = vertex, rest[0]
        elif code == "e" and rest[0] == "1":
            require(name not in captures, "Ambiguous capture")
            captures[name] = vertex, rest[1], int(rest[2])

    def clock(node):
        edges = {}
        while node != "0":
            require(node not in edges, "Clock cycle")
            parent, lo, hi = clocks[node]
            edges[node] = lo, hi
            node = parent
        return edges

    for start, end, a, b in PATHS:
        source, launch = launches[start]
        target, capture, check = captures[end]
        early, late = clock(launch), clock(capture)
        u = sum(early[v][0] for v in early.keys() - late.keys())
        v = sum(late[w][1] for w in late.keys() - early.keys())
        best = {source: 0}
        for line in frames:
            if line.startswith("a\t"):
                _, src, dst, lo, _ = line.split("\t")
                if src in best:
                    require(int(src) < int(dst), "Unordered data arc")
                    t = best[src] + int(lo)
                    best[dst] = min(best.get(dst, t), t)
        slack = u + best[target] - v - int(uncertainty) - check
        yield start, end, a, b, u, best[target], v, check, slack


def parse(text):
    values = {}
    for row in text.splitlines():
        tag, src, dst, a, b, u, d, v, check, slack = row.split("\t")
        a, b, u, d, v, check, slack = map(int, (a, b, u, d, v, check, slack))
        require((src, dst, a, b) in PATHS and tag in MODELS and (tag, a) not in values,
                "Different path or repeated case")
        require(u + d - v - 250 * tb.PS - check == slack, "Wrong hold calculation")
        values[tag, a] = slack
    require(len(values) == len(MODELS) * len(PATHS), "Missing opposing path")
    for leaf in (112, 114):
        require(all(values["mixed", leaf] <= values[wire, leaf] for wire in tc.RC), "Lost intact wire model")
    return {tag: (values[tag, 112], values[tag, 114]) for tag in MODELS}


def program(values, wrong=False):
    x, y = values["mixed"]
    total = x + y + int(wrong)
    return f"""import Pinwheel.Timing.Phase
open Pinwheel.Timing.Closure Pinwheel.Timing.Phase

def forward : HoldPath Nat := ⟨112, 114, {x}⟩
def reverse : HoldPath Nat := ⟨114, 112, {y}⟩

theorem gap : forward.slack + reverse.slack = {total} := by decide +kernel

theorem phaseBudget (x y g : Int) :
    (∃ offset, g ≤ forward.rephase offset + x ∧ g ≤ reverse.rephase offset + y) ↔
      2 * g ≤ {total} + x + y := by
  rw [pair forward reverse rfl rfl (by decide), ← gap]
  omega

#print axioms phaseBudget
"""


def certify(text):
    values = parse(text)
    source = program(values)
    status, log = proof.kernel(source)
    require(status == 0 and log.strip() == "'phaseBudget' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Opposing path proof failed: " + log[:500])
    bad = program(values, True).split("theorem phaseBudget")[0]
    status, error = proof.kernel(bad)
    require(status != 0 and "Tactic `decide` proved" in error and "is false" in error, "Wrong phase limit escaped")
    for tag, (x, y) in values.items():
        print(f"{tag:6} path hold {x / tb.PS:+.8f}, {y / tb.PS:+.8f} ps   "
              f"best common hold by leaf offsets ≤ {(x + y) // 2 / tb.PS:+.8f} ps")
    return {"Certificate.lean": source, "proof.log": log, "control.log": error}


def benchmark(name):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    path = name + "-phase.tsv"
    file_record(folder, path, BENCHMARKS[name])
    return (folder / path).read_text()


def experiment(folder, out, create):
    receipt = read_json(folder / "report.json")
    src = tb.directory(receipt["cut"])
    require(digest(src / "report.json") == receipt["source"], "Changed cut input")
    case = pair.source(src)
    work, _, (review, graphs, *_), _ = case
    clocks = clock_leaves(work, review)
    pvt = tc.PVT[0]
    raw, pins = mix.combine(case, pvt)
    require(receipt["solver"] == digest(tb.SOLVER) and receipt["attempt"] == work.name
            and hashlib.sha256(raw.encode()).hexdigest() == receipt["graphs"]["5-" + pvt], "Wrong mixed graph")
    run = subprocess.run([tb.SOLVER, "--partition", "/dev/stdin"], input=raw, text=True,
                         capture_output=True, check=True, timeout=300)
    tb.project(run.stdout, run.stderr, pins, [])
    pairs = branches(run.stdout, clocks)
    require(pairs and receipt["solver"] == digest(tb.SOLVER), "Missing cross-leaf timing")
    records = []
    for model in MODELS:
        graph = raw if model == "mixed" else (graphs / ("stock-" + model + "-" + pvt) / "graph.tsv").read_text()
        for row in paths(graph):
            records.append("\t".join(map(str, (model, *row))))
    text = "\n".join(records) + "\n"
    values = parse(text)["mixed"]
    # A path with a known start can only tie or trail the native minimum at that D input.
    observed = {(p, int(e)): (int(h), q) for line in run.stdout.splitlines()
                for kind, _, p, e, h, q, _, _ in [line.split("\t")] if kind == "internal"}
    for (q, p, *_), h in zip(PATHS, values, strict=True):
        best, start = observed[p, 1]
        require(best <= h and (best == h or start != q), "Path sum conflicts with the native minimum")
    files = {"paths.tsv": text, **certify(text)}
    for name, body in files.items():
        if create:
            (out / name).write_text(body)
        require((out / name).read_text() == body, "Changed opposing paths")
    report = dict(schema="pinwheel.timing-phase.v1", attempt=work.name, mixed=folder.name,
                  source=digest(folder / "report.json"), solver=receipt["solver"], pvt=pvt, edge=1, rate=5,
                  pairs=len(pairs), worst=pairs[0], negative=sum(p[0] < 0 for p in pairs),
                  artifacts={k: digest(out / k) for k in files}, qualified_timing=False)
    if create:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == json.loads(json.dumps(report)), "Different phase result")
    print("Opposing leaf pairs among the native minima", len(pairs), "negative", report["negative"], pairs[0])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--benchmark", choices=BENCHMARKS)
    source.add_argument("--mixed")
    parser.add_argument("--tag")
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    if args.benchmark:
        require(not args.tag and not args.recheck, "Portable phase proof uses a single name")
        certify(benchmark(args.benchmark))
    else:
        require(args.tag, "Use a local tag")
        dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        experiment(tb.directory(args.mixed), dest, not args.recheck)
