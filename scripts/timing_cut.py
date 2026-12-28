"""Check the effect of faster shared buffers on every path in the 8×4.

Use the real nine exported graphs and the original and 6% class tables.
Mark all bypass paths with a known delay. Do not simulate that delay as
a physical change. The resulting test is exact only on fixed paths with
the stated net improvement on selected paths and no adverse spillover.
"""
import argparse
import hashlib
from pathlib import Path
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_derate as td
import timing_graph as tg
import timing_parent as tp
import timing_proof as proof

MODULE = "Pinwheel.Timing.Cut"
CELLS = ("fanout1114", "fanout27")
MARK = 4000 * tb.PS
RATES = {5: 25, 6: 0}
BENCHMARKS = {
    "return": "92d25fafdeb0ef93e7c193bc706e8549eed02ea47f903f00a51501a9c6cbc9c3",
    "aperture": "e94deb872f68e054225a546dd676f35f87267bd4713b6239e71c8413e4c6b728",
    "drive": "952067faf99e09ea55a6b5d1791bfce4d5aec206a7e1c2438fb17f937aeb2ab7",
    "shield": "ae2f18121d2266b71b1c614fa662ba8132e794f2ff1c1c467365cb2d42640708",
    "widen": "a731774a2cadd0f7a95a196e1e0593220a10c6b8d2600c8eba1a599c02ac2439",
    "skew": "839157cdf4f744f32c3bfb23bd6360d7b779d6ce909d60c9a4bcebdc5bb4771a",
    "guard": "323a7ddaa3d813cd1e665c88f0a60e0d522a7428d229741b1150e4756091a0f9",
}


def probe(raw, pins, mark):
    """Make every path missing the selected buffers pay the same extra delay.

    Numbering is topological. One set contains the buffer outputs, all
    their descendants and every sink. No edge leaves this set. A path
    crosses into it exactly once, even after reconvergence.
    """
    require(mark > 0, "Nonpositive mark")
    arcs = set(pins)
    outputs = {out for _, out in arcs}
    after = set(outputs)
    lines = raw.splitlines(keepends=True)
    starts = {int(row.split("\t", 2)[1]) for row in lines if row.startswith("l\t")}
    sinks = {int(row.split("\t", 2)[1]) for row in lines if row.startswith("e\t")}
    require(starts and sinks and len(pins) == len(arcs) == len(after) > 0, "Repeated or absent cut")
    after.update(sinks)
    last, count, edges = 0, 0, []
    for i, row in enumerate(lines):
        if not row.startswith("a\t"):
            continue
        _, a, b, lo, hi = row.split("\t")
        a, b = int(a), int(b)
        require(last <= a < b and a not in sinks, "Expected ordered graph with terminal sinks")
        last = a
        edges.append((i, a, b, lo, hi))
        if a in after:
            after.add(b)
    for i, a, b, lo, hi in edges:
        selected = (a, b) in arcs
        require((b in outputs) == selected, "Extra arc into a selected buffer")
        delay = not selected and a not in after and b in after
        require(int(a in after) + selected + delay == int(b in after), "Failed cut equation")
        if selected:
            arcs.remove((a, b))
        elif delay:
            lines[i] = f"a\t{a}\t{b}\t{int(lo) + mark}\t{int(hi) + mark}\n"
            count += 1
    require(not arcs and not starts & after and count > 0, "Invalid bypass cut")
    return "".join(lines), count


def adjust(paths, corner, row):
    """Both zero macro minima, and the earlier stressed parent edge minus 100 ps.

    Only the parent trace is reused. The on-chip graph still has the
    baseline driver and 6 fF loads. Enable and clock are not shifted.
    """
    src, dst = row
    h, s = tb.changes((20000, 250, 0, 4000, 0, 4000), (src, dst))
    if src in tp.ORDER[1:]:
        group = paths[corner.split("-", 1)[1]]
        limits = tp.arrival(group["clk"]["ps"], group[src]["ps"], 5)
        require(max(limits["latest"]) + 100000 <= 4000000, "Late launch exceeds 4 ns")
        h += min(0, min(limits["earliest"]) - 100000) * tg.FS
    return h, s


def measure(work, review, graph, transitions, rates, projection):
    source = work / "timing"
    matrix, hashes = tg.inputs(source, review)
    g = read_json(graph / "report.json")
    side = read_json(transitions / "report.json")
    previous = read_json(rates / "forecast.json")
    paths = tp.checked(read_json(projection / "prediction.json")["paths"])
    require(g["solver"] == previous["solver"] == digest(tb.SOLVER)
            and g["matrix_sha256"] == side["matrix_sha256"] == tc.matrix_hash(matrix)
            and g["measurement"] == previous["review"] == digest(review / "report.json")
            and previous["attempt"] == work.name and previous["graph"] == digest(graph / "report.json")
            and g["cases"].keys() == side["cases"].keys() == hashes.keys(), "Different routed designs")
    tg.validate_transitions(transitions, side["plan"], source, side["cases"])
    base = {}
    for rate in RATES:
        path = f"classes-{rate}.tsv"
        file_record(rates, path, previous["tests"][str(rate)]["table"])
        base[rate] = (rates / path).read_text().splitlines()
    lines, reports = [], {}
    for corner in tc.CORNERS:
        key = "stock-" + corner
        receipt = g["cases"][key]
        arcs = transitions / "results" / (key + ".edges")
        lib = source / "inputs" / ("sg13cmos5l_stdcell_" + key.split("nom_")[1] + ".lib")
        raw = graph / key / "graph.tsv"
        extra = side["cases"][key]
        require(hashes[key] == receipt["sdf"] == extra["sdf"] and digest(lib) == receipt["liberty"]
                and digest(arcs) == receipt["transitions"] == extra["edges"]
                and digest(raw) == receipt["graph"], "Changed graph or inputs")
        vertices = {}
        tg.compile_case(source / "results" / (key + ".sdf"), lib, matrix[key], raw, arcs, vertices, verify=True)
        ids = {v: i for i, v in vertices.items()}
        pins = [(ids[n + "/A", e], ids[n + "/X", e]) for n in CELLS for e in (0, 1)]
        for rate in RATES:
            label = str(rate) + "-" + corner
            text = td.reweight(raw.read_text(), rate)
            tagged, count = probe(text, pins, MARK)
            run = subprocess.run([tb.SOLVER, "--partition", "/dev/stdin"], input=tagged, text=True,
                                 capture_output=True, check=True, timeout=120)
            tb.project(run.stdout, run.stderr, matrix[key].keys(), [])
            marked = tb.unpack(run.stderr)
            original = tb.unpack("\n".join(row.split("\t", 1)[1] for row in base[rate]
                                           if row.startswith(corner + "\t")))
            reports[label] = dict(pins=[list(p) for p in pins], count=count,
                                  probe=hashlib.sha256(tagged.encode()).hexdigest())
            for group in sorted(original):
                h, s = adjust(paths, corner, group)
                values = [number + shift for table in (original, marked)
                          for (number, _, _), shift in zip(table[group], (h, s), strict=True)]
                lines.append("\t".join(map(str, [rate, corner, *group, *values])))
            print(label, count, "marked arcs", flush=True)
    require(g["solver"] == digest(tb.SOLVER), "Solver changed")
    return "\n".join(lines) + "\n", reports


def parse(text):
    cases = {}
    for line in text.splitlines():
        rate, corner, src, dst, h, s, a, b = line.split("\t")
        key = int(rate), corner, src, dst
        require(key not in cases and int(rate) in RATES and corner in tc.CORNERS
                and (src, dst) in tb.COUNTS, "Unexpected cut case")
        h, s, a, b = map(int, (h, s, a, b))
        require(h <= a <= h + MARK and b <= s <= b + MARK, "Invalid bypass displacement")
        cases[key] = h, s, a, b
    require(len(cases) == len(RATES) * len(tc.CORNERS) * len(tb.COUNTS), "Incomplete cut analysis")
    return cases


def sections(text):
    groups = {(rate, slow): [] for rate in RATES for slow in (False, True)}
    for (rate, corner, _, _), values in parse(text).items():
        groups[rate, corner.endswith(tc.PVT[1])].append(values)
    return groups


def bounds(rows):
    return tuple(map(min, zip(*rows, strict=True)))


def room(values, guard, early, late):
    require(min(guard, early, late) >= 0 and max(early, late) <= MARK, "Outside cut range")
    h, s, a, b = values
    return min(h, a - early) - guard, min(s + late, b + MARK) - guard


def show(text, early, slow_late):
    passed = True
    for (rate, slow), rows in sections(text).items():
        guard = RATES[rate] * tb.PS
        values = bounds(rows)
        h, s, a, b = values
        floor, ceiling = room(values, guard, early * tb.PS, slow_late * tb.PS if slow else 0)
        passed &= min(floor, ceiling) >= 0
        print(f"{rate}% {'slow' if slow else 'other'}: baseline {h / tb.PS:.6f}, {s / tb.PS:.6f} ps"
              f" | early loss ≤ {(a - guard) / tb.PS:.6f}, late gain ≥ {max(0, guard - s) / tb.PS:.6f} ps"
              f" | bypass setup ≥ {(b + MARK) / tb.PS:.6f} ps | after guard {floor / tb.PS:.6f}, {ceiling / tb.PS:.6f} ps")
    return passed


def render(groups, wrong=False):
    def point(values):
        h, s, a, b = values
        return f"⟨⟨{h}, {s}⟩, ⟨{a}, {b}⟩⟩"

    text = """import Pinwheel.Timing.Cut
open Pinwheel.Timing.Cut
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
deriving instance DecidableEq for Pinwheel.Timing.Closure.Margin
deriving instance DecidableEq for Row
"""
    for i, rows in enumerate(groups.values()):
        first, *rest = map(point, rows)
        h, s, a, b = bounds(rows)
        if wrong:
            a += 1
        text += f"""
def first{i} : Row := {first}
def rest{i} : List Row := [{', '.join(rest)}]
theorem checked{i} : combine first{i} rest{i} = {point((h, s, a, b))} := by
  decide +kernel
"""
        if not wrong:
            text += f"""theorem limits{i} (e l g : Nat) :
    (∀ r ∈ first{i} :: rest{i}, r.safe {MARK} e l g) ↔
      (g : Int) ≤ {h} ∧ (g : Int) + e ≤ {a} ∧ (g : Int) ≤ {s} + l ∧
      (g : Int) ≤ {b} + {MARK} :=
  Pinwheel.Timing.Cut.range checked{i} {MARK} e l g
#print axioms limits{i}
"""
    return text


def check(text):
    groups = sections(text)
    program = render(groups)
    status, log = proof.kernel(program)
    require(status == 0 and log.splitlines() == [
        f"'limits{i}' depends on axioms: [propext, Classical.choice, Quot.sound]" for i in range(len(groups))],
        "Failed speedup certificate: " + log[:500])
    status, error = proof.kernel(render(groups, wrong=True))
    require(status != 0 and error.count("Tactic `decide` proved") == error.count("is false") == len(groups),
            "Missed a relaxed early threshold")
    return {"Certificate.lean": program, "proof.log": log, "control.log": error}


def experiment(out, work, refs, create):
    text, stats = measure(work, *refs)
    files = {"cases.tsv": text, **check(text)}
    for name, content in files.items():
        if create:
            (out / name).write_text(content)
        require((out / name).read_text() == content, "Different cut measurement or proof")
    reports = [root / ("forecast.json" if i == 3 else "prediction.json" if i == 4 else "report.json")
               for i, root in enumerate(refs)]
    record = dict(schema="pinwheel.timing-cut.v1", attempt=work.name, cells=list(CELLS),
                  inputs=[r.name for r in refs], evidence=[digest(p) for p in reports],
                  cases=stats, unit_per_ps=tb.PS, mark=MARK, qualified_timing=False,
                  artifacts={k: digest(out / k) for k in files})
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Changed cut evidence")
    return text


def verify(tag, work):
    folder = tb.directory(tag)
    refs = [tb.directory(n) for n in read_json(folder / "report.json")["inputs"]]
    text = experiment(folder, work, refs, False)
    require(show(text, 200, 120), "Selected buffer bounds do not meet the objective")
    return dict(tag=tag, sha256=digest(folder / "report.json"), cells=list(CELLS))


def benchmark(name):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    path = name + "-cut.tsv"
    file_record(folder, path, BENCHMARKS[name])
    return (folder / path).read_text()


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--attempt")
    source.add_argument("--benchmark", choices=BENCHMARKS)
    names = ("review", "graph", "transitions", "derate", "projection")
    for label in (*names, "tag"):
        parser.add_argument("--" + label)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--early-loss-ps", type=int, default=200)
    parser.add_argument("--slow-gain-ps", type=int, default=120)
    parser.add_argument("--require-pass", action="store_true")
    args = parser.parse_args()
    selected = [getattr(args, n) for n in names]
    if args.benchmark:
        require(not (args.tag or args.recheck or any(selected)), "No local evidence with a benchmark")
        result = benchmark(args.benchmark)
        check(result)
    else:
        require(all(selected) and args.tag, "Specify all local inputs and a fresh tag or --recheck")
        output = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        result = experiment(output, tb.directory(args.attempt), [tb.directory(n) for n in selected], not args.recheck)
    fits = show(result, args.early_loss_ps, args.slow_gain_ps)
    print("PASS" if fits else "FAIL", "under common path bounds. Re-extract and time any physical change.")
    require(fits or not args.require_pass, "Proposed speedup is outside the budget")
