"""Enclose both resistance extractions of the same chip in a common timing graph.

Keep PVT, load, launcher and host assumptions fixed. Require the unchanged
MAX, recompile the physical graphs and replay the original three-network
test as a subset. Use OpenSTA on the complete networks as a separate
check. Independent choices on timing arcs need not occur in silicon.
"""
import argparse
from pathlib import Path
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_cut as cut
import timing_derate as td
import timing_graph as tg
import timing_interface as ti
import timing_mixed as mix
import timing_parent as tp
import timing_resistance as itf
import timing_spillover as pair

BENCHMARKS = {
    "drive": "6a66c9404f78cee920f70006558a20784ba15c5c72e3d2ba472d3733fc4d13b4",
    "shield": "b2abb06abeff221ef3a71a8e873ff4bce50468335676f5b97c38534db33edf0f",
    "widen": "89a7422e34e61f998dbd48345df1d958628d9466c832b86fb14740787979110b",
    "skew": "d066fe60313923afc776c8713a16a8b6bf1f542ffa143cff2f5cc88822a07a7a",
    "guard": "3c124dac71f5deb2e6a899a1416f5b7a547e785ff3f651bb0b570b91560c426b",
}


def benchmark(name):
    root = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file = name + "-networks.tsv"
    file_record(root, file, BENCHMARKS[name])
    text = (root / file).read_text()
    nested(mix.parse(text), mix.parse(mix.benchmark(name)))
    return text


def nested(all_models, original):
    require(all_models.keys() == original.keys() and all_models, "Changed path classes")
    for k, (bound, reference, *_) in all_models.items():
        require(bound <= original[k][0] and reference == original[k][1], "Lost an original model")


def alternate(work, review, host, sent, graphs, arcs, trial):
    original, _ = tg.inputs(work / "timing", review)
    early = ti.evidence(host, work / "timing", review, trial)[0]
    route = read_json(review / "report.json")["route"]
    measured, _ = itf.reopen(work, sent, original, trial, route, early)
    matrix, hashes = tg.inputs(sent / "timing", sent)
    g = read_json(graphs / "report.json")
    side = read_json(arcs / "report.json")
    require(g["measurement"] == digest(sent / "report.json") and g["solver"] == digest(tb.SOLVER)
            and g["matrix_sha256"] == tc.matrix_hash(matrix) == side["matrix_sha256"]
            and g["cases"].keys() == side["cases"].keys() == hashes.keys(), "Different resistance graphs")
    tg.validate_transitions(arcs, side["plan"], sent / "timing", side["cases"])
    for key, sha in hashes.items():
        e, c = side["cases"][key], g["cases"][key]
        require(e["sdf"] == sha == c["sdf"] and c["transitions"] == e["edges"], "Changed transition SDF")
        for ext in ("edges", "log"):
            file_record(arcs / "results", key + "." + ext, e[ext])
        for field in ("graph", "replay", "exhaustive"):
            file_record(graphs / key, field + ".tsv", c[field])
        tg.same_extrema((graphs / key / "replay.tsv").read_text(), (graphs / key / "exhaustive.tsv").read_text())
    return (sent, None, (sent, graphs, arcs, None, None), None), measured


def aligned_graphs(base, second, pvt):
    sources = {}
    reference = None
    for model in tc.RC:
        key = "stock-" + model + "-" + pvt
        for i, case in enumerate((base, second)):
            raw, clocks, data, pins = pair.circuit(case, key, alternate=i == 1)
            if reference is None:
                reference = clocks, data, pins
            require((clocks, data, pins) == reference, "Different timing vertices across extractions")
            sources[i, model] = raw
    require(sources[0, "MAX"] == sources[1, "MAX"], "Identical MAX extraction changed")
    return tuple({m: sources[i, m] for m in tc.RC} for i in (0, 1)), reference[2]


def intact(raw, rate, paths, corner, pins, measured):
    graph = td.reweight(raw, rate, terminal="direct")
    proc = subprocess.run([tb.SOLVER, "--partition", "/dev/stdin"], input=graph, text=True,
                          capture_output=True, check=True, timeout=300)
    check = None
    if rate == 5:
        check = tb.compare(proc.stdout, proc.stderr, {k: measured[k + "-" + corner] for k in tb.REPLAY})
        require(all(not r["sign_changes"] for profile in check.values() for r in profile.values()),
                "Sign mismatch against intact measurements")
    else:
        tb.project(proc.stdout, proc.stderr, pins, [])
    changes = {k: cut.adjust(paths, corner, k) for k in tb.COUNTS}
    groups = {(s, d, i): item[0] + changes[s, d][i] for (s, d), pair in tb.unpack(proc.stderr).items()
              for i, item in enumerate(pair)}
    return mix.scores(proc.stdout, changes), groups, check


def contain(wide, primary, alternates):
    require(wide and primary.keys() == wide.keys() and len(alternates) == len(tc.RC)
            and all(pins.keys() == wide.keys() for pins in alternates), "Different measured endpoints")
    for pin, (_, h, s) in wide.items():
        require(all(h <= scores[pin][1] and s <= scores[pin][2] for scores in [primary, *alternates]),
                "Endpoint enclosure lost a measured case")


def experiment(out, folder, host, sent, graphs, arcs, trial, create, *, partitions=None, hulls=None):
    inputs = (folder, host, sent, graphs, arcs)
    solver = digest(tb.SOLVER)
    original = read_json(folder / "report.json")
    source = tb.directory(original["cut"])
    require(digest(source / "report.json") == original["source"] and solver == original["solver"],
            "Different mixed timing source")
    base = pair.source(source)
    work, _, (review, _, _, _, parent), singles = base
    require(original["attempt"] == work.name, "Wrong source layout")
    second, measured = alternate(work, review, host, sent, graphs, arcs, trial)
    paths = tp.checked(read_json(parent / "prediction.json")["paths"])
    rows, previous, projected, comparison = [], [], {}, {}
    matrices = {r: {} for r in cut.RATES}
    intact_sets = {r: {} for r in cut.RATES}
    for pvt in tc.PVT:
        (ordinary, changed), pins = aligned_graphs(base, second, pvt)
        prior = mix.envelope(list(ordinary.values()))
        outer = [td.reweight(graph, 5, terminal="enclose") for graph in changed.values()]
        merged = mix.hull([prior, mix.envelope(outer)])
        if hulls is not None:
            require(pvt not in hulls, "Repeated mixed graph")
            hulls[pvt] = merged, pins
        for rate in cut.RATES:
            key = f"{rate}-{pvt}"
            old, earlier, sha = mix.test_graph(prior, pins, pvt, rate, paths, singles)
            require(sha == original["graphs"][key], "Changed primary envelope")
            previous.extend(old)
            large, results, projected[key] = mix.test_graph(
                merged, pins, pvt, rate, paths, singles, partitions=partitions)
            rows.extend(large)
            others = []
            for model, raw in changed.items():
                corner = model + "-" + pvt
                other, limits, checks = intact(raw, rate, paths, corner, pins, measured)
                for line in large:
                    _, _, s, d, index, bound, *_ = line.split("\t")
                    require(int(bound) <= limits[s, d, int(index)], "Class escaped the enlarged enclosure")
                if checks is not None:
                    comparison[corner] = checks
                others.append(other)
                intact_sets[rate][corner] = other
            contain(results, earlier, others)
            matrices[rate][pvt] = results
            print(key, tc.summarize({key: results}), flush=True)
    require(digest(tb.SOLVER) == solver, "Changed native program")
    file_record(folder, "limits.tsv", original["artifacts"]["limits.tsv"])
    expected = (folder / "limits.tsv").read_text()
    require(expected == "\n".join(previous) + "\n", "Different primary path results")
    text = "\n".join(rows) + "\n"
    nested(mix.parse(text), mix.parse(expected))
    mix.summary(text)
    files = {"limits.tsv": text}
    for rate, matrix in matrices.items():
        points = {p: tuple(min(m[p][i] for m in matrix.values()) for i in (1, 2)) for p in pins}
        files[f"pins-{rate}.tsv"] = cap.pack(points)
    for name, contents in files.items():
        if create:
            (out / name).write_text(contents)
        require((out / name).read_text() == contents, "Different combined input table")
    record = dict(schema="pinwheel.timing-networks.v1", attempt=work.name,
                  inputs={a.name: digest(a / "report.json") for a in inputs}, solver=solver, graphs=projected,
                  comparison=comparison, artifacts={name: digest(out / name) for name in files},
                  alternate={str(k): tc.summarize(v) for k, v in intact_sets.items()},
                  mixed={str(k): tc.summarize(v) for k, v in matrices.items()}, qualified_timing=False)
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Different combined experiment")
    print(record["mixed"])
    return matrices, intact_sets


def replay(folder, source, trial, *, partitions=None, hulls=None):
    """Recompute both whole-chip tests before using these data for placement."""
    record = read_json(folder / "report.json")
    keys = ["pinwheel." + k for k in ("timing-mixed.v1", "timing-interface.v1", "timing-resistance.v2",
                                       "timing-graph.v1", "transitions.v2")]
    raw = {}
    for name, sha in record["inputs"].items():
        path = tb.directory(name)
        file_record(path, "report.json", sha)
        key = read_json(path / "report.json")["schema"]
        require(key in keys and key not in raw, "Unexpected or repeated physical input")
        raw[key] = path
    require(set(keys) == raw.keys() and raw[keys[0]] == source, "Not an extension of the primary mixed test")
    return experiment(folder, *(raw[k] for k in keys), trial, False, partitions=partitions, hulls=hulls)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", choices=BENCHMARKS)
    fields = ("mixed", "interface", "resistance", "graph", "transitions")
    for field in (*fields, "tag"):
        parser.add_argument("--" + field)
    parser.add_argument("--trial", type=Path)
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    sources = [getattr(args, k) for k in fields]
    if args.benchmark:
        require(not any(sources) and not args.tag and not args.trial and not args.recheck,
                "Pass a tracked benchmark alone")
        mix.summary(benchmark(args.benchmark))
    else:
        require(all(sources) and args.tag and args.trial, "Specify both experiments, timing sources and local tag")
        dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        experiment(dest, *(tb.directory(name) for name in sources), args.trial.resolve(strict=True), not args.recheck)
