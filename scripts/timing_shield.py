"""Choose one extra private D stage for locally mixed wire delays.

Preserve different targets for the intact networks at two rates. Charge
each target before intersecting 21 rows (39 with alternate resistance)
in the same Lean screen.
These are placement hypotheses on an already measured chip. The extra
stages still need independent extraction and validation after routing.
"""
import argparse
from collections import Counter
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
import timing_measure as tm
import timing_mixed as mix
import timing_networks as networks
import timing_parent as tp
import timing_readback as tr
import timing_region as regional

TARGETS = {"mixed": 1000, "five": 25000, "six": 0}

BENCHMARKS = {
    "aperture": "d7b04a94d425dc7565b4356567c949d515a7f3e39b0291d4b3d4913ba58a11c1",
    "drive": "eae18eb6e1041ff6d57d906b85c4e968264d8c18c68202dc39dd312dca9084e5",
    "shield": "5ae0dde66e43342855e036c2fb1abcb0b3491c87aa0919742e09d6c63d985f5c",
    "widen": "97f1acd214ab6903bd1b2e3967b3b21cafe09875f2bef406373658f84ce33cd2",
    "skew": "d648338ea7a7a2472520cd76dc43154a4c2e56299880d5d61e32c4f045e7cd29",
    "guard": "14aa097e40e87eaa113c4fe107a99909386e7ec98058c07d54165cc64719c340",
}


def reconcile(points, single, varied):
    """Match both joint minima to the independently retained class tables."""
    mixed = mix.limits(varied, 5)
    for i in (0, 1):
        candidates = [mixed[i][0] // tg.FS - TARGETS["mixed"]]
        for rate, group in ((5, "five"), (6, "six")):
            value = min(v[i] for key, v in single.items() if key[0] == rate)
            candidates.append(value // tg.FS - TARGETS[group])
        require(min(v[i] for v in points.values()) == min(candidates), "Joint target or minima changed")


# SHA-256 of the 39-condition table and separate 5% and 6% intact
# minima (hold, setup in fs) from timing_networks' alternate replay.
WIDE = {
    "drive": ("286ecfba69b39d16961e8203ef584f4b4091d5d75112352e633834e6dedbad0b", (25202, 312417), (16899, 140556)),
    "shield": ("1b406f23b54e7bba0d4ec3b10767bf9db1754f41b55a5e1a9711e9116b89905d", (25202, 308476), (20280, 107953)),
    "widen": ("88a388b327a96c09b2c383c0353d29c3dbbe7b399718e473e700e7ee02708a8d", (25202, 222512), (20303, 20687)),
    "skew": ("b381a63d74cfe5db4b5b4a00a8f73b3af181844e933f1a6e7728549fb1c91573", (25202, 221588), (20305, 19754)),
    "guard": ("dcff54d6eda017d114f30d0259ecddcaf7b0e1a22bb599576765e7e2f887950e", (27166, 209648), (22614, 7654)),
}


def no_improvement(earlier, later):
    """The 18 new intact observations and wider hull can only tighten a score."""
    require(earlier.keys() == later.keys() and
            all(h <= earlier[p][0] and s <= earlier[p][1] for p, (h, s) in later.items()),
            "Enlarging the set of wire choices raised an endpoint bound")


# Same 36 intact conditions and driver, with 102 ps and the borrowed row
# in place of the vacant 100 ps projection in all three mixed conditions.
ROW = {
    "drive": "53328988a777880873b587dd07d31bb1144ea2c00c33f4f600ebd1ea4c3e16a0",
    "widen": "000f2d04a75c8a95fa639a318d2714ad03e59491b82512fb00c2874f4e3a3d44",
    "skew": "9be9c40622a34d3d9f2d4b77484f49b8f62372a611a1169654b7610678ecc1dc",
    "guard": "6b427fbd8cc79f01bb7a132ab1c77c974da405387151c80014e5266c8a2c0947",
}


def benchmark(name, wide=False, *, row=False):
    root = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    require(not row or wide, "Borrowed profile needs the wider table")
    path = name + ("-row.tsv" if row else "-wide.tsv" if wide else "-joint.tsv")
    single = cut.parse(cut.benchmark(name))
    if wide:
        sha, five, six = WIDE[name]
        if row:
            sha = ROW[name]
        for rate, minima in ((5, five), (6, six)):
            single[rate, "alternate"] = tuple(v * tg.FS for v in minima)
    else:
        sha = BENCHMARKS[name]
    file_record(root, path, sha)
    points = cap.unpack((root / path).read_text())
    varied = networks if wide else mix
    records = mix.parse(varied.benchmark(name))
    if row:
        records = regional.translate(records, regional.slots.benchmark(), True, 0, regional.ADVANCE)
    reconcile(points, single, records)
    if wide:
        # Compare primary → both → row, one inclusion at a time.
        prior = benchmark(name, wide=row)
        no_improvement(prior, points)
        if row:
            require(all(s == prior[p][1] for p, (_, s) in points.items()), "Changed row setup")
    return points


def certify(name, wide=False, *, row=False):
    points = benchmark(name, wide, row=row)
    cells, ideal, outputs, plan = cap.check(points, 0, tm.TANDEM if wide else tm.BUS)
    stats = Counter(plan.values())
    experiment = "row" if row else "both" if wide else "primary"
    print(f"{name:9} {experiment:7} joint extra reserve in fs   menu {cells}, ideal {ideal}, fixed output {outputs}. "
          f"Missing {stats['none']}, edits {len(plan)-stats['none']-stats['keep']}")
    return cells, ideal, outputs, plan


def complete(raw, pins, rate, corner, paths, classes):
    """Recompute each unmodified network with the same launch limits as the mixed graph."""
    run = subprocess.run([tb.SOLVER, "--partition", "/dev/stdin"], input=td.reweight(raw, rate),
                         text=True, capture_output=True, check=True, timeout=300)
    tb.project(run.stdout, run.stderr, pins, [])
    offsets = {key: cut.adjust(paths, corner, key) for key in tb.COUNTS}
    for key, row in tb.unpack(run.stderr).items():
        actual = tuple(r[0] + d for r, d in zip(row, offsets[key], strict=True))
        require(actual == classes[rate, corner, *key][:2], "Different intact timing class")
    return mix.scores(run.stdout, offsets)


def matrices(folder, work, wider=None, trial=None, *, row=False, partitions=None):
    report = read_json(folder / "report.json")
    require(report["attempt"] == work.name, "Mixed test belongs to another layout")
    source = tb.directory(report["cut"])
    # Includes cut verification, graph recompilation, the physical transition
    # inventory and the exact native mixed replay at both rates.
    if wider:
        require(trial, "Need the original trial to verify the alternate extraction")
        if row and partitions is None:
            partitions = {}
        data, alternate = networks.replay(wider, folder, trial, partitions=partitions)
        if row:
            records = mix.parse((wider / "limits.tsv").read_text())
            data[5] = regional.screen(data[5], partitions, records)
    else:
        data = mix.measure(source, folder, False, (5, 6))
    original = read_json(source / "report.json")
    graphs, parent = (tb.directory(original["inputs"][i]) for i in (1, 4))
    paths = tp.checked(read_json(parent / "prediction.json")["paths"])
    table = cut.parse((source / "cases.tsv").read_text())
    receipt = read_json(graphs / "report.json")
    result = {"mixed": data[5], "five": {}, "six": {}}
    pins = set(cap.pin_names())
    for corner in tc.CORNERS:
        key = "stock-" + corner
        file_record(graphs / key, "graph.tsv", receipt["cases"][key]["graph"])
        raw = (graphs / key / "graph.tsv").read_text()
        for rate, name in ((5, "five"), (6, "six")):
            result[name][corner] = complete(raw, pins, rate, corner, paths, table)
            print("checked", rate, corner, flush=True)
    if wider:
        for rate, name in ((5, "five"), (6, "six")):
            require(alternate[rate].keys() == result[name].keys(), "Different alternate corners")
            result[name].update({"itf-" + k: v for k, v in alternate[rate].items()})
    require(report["solver"] == digest(tb.SOLVER), "Solver changed")
    return result


def debit(data, targets):
    require(data.keys() == targets.keys() and all(g >= 0 for g in targets.values()), "Wrong targets")
    result = {}
    for name, matrix in data.items():
        g = targets[name]
        for corner, pins in matrix.items():
            result[name + "-" + corner] = {p: (q, h - g, s - g) for p, (q, h, s) in pins.items()}
    return result


def proposed(selected, edits, menu=tm.SHIELD):
    cells = {p: c for p, c in selected.items() if c != "keep"}
    require("mixed" not in edits, "Repeated mixed repair")
    diodes = {d["net"] for d in edits.get("diodes", [])}
    protected = {r["pin"] for r in [*edits["edits"], *tr.secondary(edits)]
                 if r["branch"] in diodes}
    require(cells and all(p.endswith("/D") and k in menu for p, k in cells.items())
            and not cells.keys() & protected,
            "Expected new private unprotected register delays only")
    return cells


def options(table, out, create, menu, extra):
    if create:
        tc.screen(out, table, extra, menu, TARGETS)
    screen = read_json(out / "screen.json")
    for name, key in (("windows.tsv", "output"), ("matrix.tsv", "input"), ("options.tsv", "options")):
        file_record(out, name, screen[key + "_sha256"])
    selected = tc.verify_choices((out / "windows.tsv").read_text(), table, menu, extra)
    require(screen["matrix_sha256"] == tc.matrix_hash(table) and screen["guard_fs"] == extra
            and screen["counts"] == dict(Counter(selected.values()))
            and screen["assumptions_fs"] == {k: list(v) for k, v in menu.items()}, "Different repair screen")
    for p, cell in selected.items():
        if cell == "none":
            print("No fit", p, tc.margins(table, p, extra))
    return selected


def reduction(table, selected, menu, extra):
    # Keep every endpoint relative to its original family reserve. The
    # new common guard affects the choices, never the reference table.
    points = {}
    for pin in cap.pin_names():
        need, room = tc.margins(table, pin, 0)
        points[pin] = -need, room
    cells, ideal, outputs, plan = cap.check(points, extra, menu)
    require(all(selected[p] == v for p, v in plan.items()), "Reduced and full choices differ")
    print("Register ceiling (fs)", cells, "ideal", ideal, "fixed outputs", outputs)
    return cap.pack(points)


def selection(folder, work, out, create, *, bus=False, analyze=False, wider=None, trial=None, row=False,
              extra=0):
    require(type(extra) is int and extra >= 0, "Extra reserve must be nonnegative whole fs")
    require(not wider or bus, "The enlarged experiment includes the matched bank")
    require(not row or wider, "The row projection requires both extractions")
    data = matrices(folder, work, wider, trial, row=row)
    table = debit(data, TARGETS)
    pins = set(cap.pin_names())
    require(len(table) == (39 if wider else 21) and all(row.keys() == pins for row in table.values()),
            "Incomplete timing matrix")
    control = None
    if bus:
        original = out / "general"
        if create:
            original.mkdir()
        first = options(table, original, create, tm.BUS if wider else tm.SHIELD, extra)
        control = digest(original / "screen.json")
    menu = tm.TANDEM if wider else tm.BUS if bus else tm.SHIELD
    selected = options(table, out, create, menu, extra)
    text = reduction(table, selected, menu, extra)
    path = out / "joint.tsv"
    if create:
        path.write_text(text)
    require(path.read_text() == text, "Changed joint windows")
    if analyze:
        cells = None
    else:
        edits = read_json(work / "route/edits.json")
        cells = proposed(selected, edits, menu)
        if bus:
            require("none" in first.values(), "The ordinary estimates already fit")
            netlist, _ = tr.statements((work / "route/implemented.v").read_text())
            tr.bus_cells(cells, netlist, edits, word=row)
    raw = {k: tc.summarize(m) for k, m in data.items()}
    record = dict(schema="pinwheel.timing-shield.v1", attempt=work.name, mixed=folder.name,
                  source=digest(folder / "report.json"), parent=digest(work / "route/edits.json"),
                  bus=bus, general=control, timing=raw, targets_fs=TARGETS, screen=digest(out / "screen.json"),
                  artifacts={"joint.tsv": digest(path)}, cells=cells, qualified_timing=False)
    if extra:
        record["extra_fs"] = extra
    if row:
        record["row"] = regional.profile()
    if wider:
        record.update(networks=wider.name, alternate=digest(wider / "report.json"))
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Different shield request")
    print("Screen counts", dict(Counter(selected.values())), flush=True)
    return dict(tag=out.name, sha256=digest(out / "report.json"), cells=cells)


def verify(tag, work, trial=None):
    out = tb.directory(tag)
    report = read_json(out / "report.json")
    require(report["cells"], "No admissible repair")
    wider = tb.directory(report["networks"]) if report.get("networks") else None
    return selection(tb.directory(report["mixed"]), work, out, False, bus=report["bus"], wider=wider, trial=trial,
                     row="row" in report, extra=report.get("extra_fs", 0))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mixed", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--bus", action="store_true", help="Also try two local estimates on the NOR bank")
    parser.add_argument("--networks", help="Recheck a two-extraction envelope and all 36 intact graphs")
    parser.add_argument("--row", action="store_true", help="Charge the projected row and 102 ps in mixed cases")
    parser.add_argument("--trial", type=Path, help="Original extraction inputs for --networks")
    parser.add_argument("--analyze", action="store_true", help="Check windows without requesting a route")
    parser.add_argument("--extra-fs", type=int, default=0, help="Common reserve on top of each family target")
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    source = tb.directory(args.mixed)
    attempt = tb.directory(read_json(source / "report.json")["attempt"])
    dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
    selection(source, attempt, dest, not args.recheck, bus=args.bus, analyze=args.analyze, row=args.row,
              extra=args.extra_fs,
              wider=tb.directory(args.networks) if args.networks else None,
              trial=args.trial.resolve(strict=True) if args.trial else None)
