"""Choose one extra private D stage for locally mixed wire delays.

Preserve different targets for the intact networks at two rates. Charge
each target before intersecting all 21 rows in the same Lean screen.
These are placement hypotheses on an already measured chip. The extra
stages still need independent extraction and validation after routing.
"""
import argparse
from collections import Counter
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_cut as cut
import timing_derate as td
import timing_measure as tm
import timing_mixed as mix
import timing_parent as tp
import timing_readback as tr

TARGETS = {"mixed": 1000, "five": 25000, "six": 0}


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


def matrices(folder, work):
    report = read_json(folder / "report.json")
    require(report["attempt"] == work.name, "Mixed test belongs to another layout")
    source = tb.directory(report["cut"])
    # Includes cut verification, graph recompilation, the physical transition
    # inventory and the exact native mixed replay at both rates.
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


def proposed(selected, edits):
    cells = {p: c for p, c in selected.items() if c != "keep"}
    require("mixed" not in edits, "Repeated mixed repair")
    diodes = {d["net"] for d in edits.get("diodes", [])}
    protected = {r["pin"] for r in [*edits["edits"], *tr.secondary(edits)]
                 if r["branch"] in diodes}
    require(cells and all(p.endswith("/D") and k in tm.SHIELD for p, k in cells.items())
            and not cells.keys() & protected,
            "Expected new private unprotected register delays only")
    return cells


def selection(folder, work, out, create):
    data = matrices(folder, work)
    table = debit(data, TARGETS)
    require(len(table) == 21 and all(row.keys() == set(cap.pin_names()) for row in table.values()),
            "Incomplete timing matrix")
    if create:
        tc.screen(out, table, 0, tm.SHIELD, TARGETS)
    screen = read_json(out / "screen.json")
    for name, key in (("windows.tsv", "output"), ("matrix.tsv", "input"), ("options.tsv", "options")):
        file_record(out, name, screen[key + "_sha256"])
    selected = tc.verify_choices((out / "windows.tsv").read_text(), table, tm.SHIELD, 0)
    require(screen["matrix_sha256"] == tc.matrix_hash(table) and screen["guard_fs"] == 0
            and screen["counts"] == dict(Counter(selected.values()))
            and screen["assumptions_fs"] == {k: list(v) for k, v in tm.SHIELD.items()},
            "Different repair screen")
    for p, cell in selected.items():
        if cell == "none":
            print("No fit", p, tc.margins(table, p, 0))
    cells = proposed(selected, read_json(work / "route/edits.json"))
    raw = {k: tc.summarize(m) for k, m in data.items()}
    record = dict(schema="pinwheel.timing-shield.v1", attempt=work.name, mixed=folder.name,
                  source=digest(folder / "report.json"), parent=digest(work / "route/edits.json"),
                  timing=raw, targets_fs=TARGETS, screen=digest(out / "screen.json"),
                  cells=cells, qualified_timing=False)
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Different shield request")
    print("Private D repairs", dict(Counter(cells.values())), flush=True)
    return dict(tag=out.name, sha256=digest(out / "report.json"), cells=cells)


def verify(tag, work):
    out = tb.directory(tag)
    return selection(tb.directory(read_json(out / "report.json")["mixed"]), work, out, False)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mixed", required=True)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    source = tb.directory(args.mixed)
    attempt = tb.directory(read_json(source / "report.json")["attempt"])
    dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
    selection(source, attempt, dest, not args.recheck)
