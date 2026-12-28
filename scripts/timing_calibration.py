"""Can one effect per menu entry justify the observed register repairs?

Read two verified joint screens. Each matched row uses whole fs after
the reserve for its test has already been subtracted. The endpoint
scores can change their controlling path between the two routes.
"""
import argparse
from collections import defaultdict

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_detour as detour
import timing_measure as tm
import timing_proof as proof
import timing_readback as tr
import timing_shield as sh
from timing_route_worker import LOCAL_LIMITS

MODULE = "Pinwheel.Timing.Calibration"
BENCHMARKS = {
    "shield": ("drive", "f3f2574265291a097cb588c1fe179458e6720910e3931c72f1fb0b0673595044", "primary", 0),
    "widen": ("drive", "3d0506523b1c4236470d9dd9f2c4b1bb06c97bd302ba8ed94862880359a73368", "both", 0),
    "skew": ("drive", "cb3358eb0fcab9c5843ab499ae38f5b116edb768ba3bc503e42b0c33635ca9f1", "row", 0),
    "guard": ("drive", "81ca598beff01db87ef48271486a7210d09dad231122349b9d28da82de98a621", "row", 2166),
}
CONDITIONS = tuple(sorted(f"{test}-{case}" for test in sh.TARGETS for case in
                          (tc.PVT if test == "mixed" else tc.CORNERS)))
WIDE_CONDITIONS = tuple(sorted(CONDITIONS + tuple(
    f"{g}-itf-{c}" for g in ("five", "six") for c in tc.CORNERS)))


def limits(samples):
    """Tightest common requirements and tightest bounds on the observed changes."""
    require(samples, "No measured changes")
    return (max(-h for h, _, _, _ in samples), min(x - h for h, _, x, _ in samples),
            max(s - y for _, s, _, y in samples), min(s for _, s, _, _ in samples))


def peak(bounds):
    need, gain, cost, room = bounds
    return min(gain - need, room - cost)


def program(groups, wrong=False):
    src = f"import {MODULE}\nopen {MODULE}\n"
    if max(map(len, groups.values()), default=0) > 1024:
        # Each sample consumes recursive kernel reductions even in a flat batch.
        src += "set_option maxRecDepth 8192\n"
    for i, samples in enumerate(groups.values()):
        need, gain, cost, room = bounds = limits(samples)
        rows = [f"⟨⟨{a}, {b}⟩, ⟨{x}, {y}⟩⟩" for a, b, x, y in samples]
        blocks = []
        for j in range(1, len(rows), 24):
            block = f"batch{i}_{j}"
            src += f"def {block} : List Sample := [{', '.join(rows[j:j+24])}]\n"
            blocks.append(block)
        src += f"""
def first{i} : Sample := {rows[0]}
def rest{i} : List Sample := List.flatten [{', '.join(blocks)}]

theorem limits{i} : jointLimits first{i} rest{i} = ⟨{need}, {gain + int(wrong)}, {cost}, {room}⟩ := by
  decide +kernel
"""
        if wrong:
            break
        src += f"""
theorem ceiling{i} (g : Int) :
    (∃ e, ∀ s ∈ first{i} :: rest{i}, s.fits g e) ↔ g ≤ {peak(bounds)} := by
  rw [feasible, limits{i}]
  rfl

#print axioms ceiling{i}
"""
    return src


def reduce_pin(series, first=0):
    return tuple(min(row[i] for row in series) for i in (first, first + 1))


def selected(points, wide=False, extra=0):
    """Apply the common guard while retaining comparable observations between runs."""
    require(type(extra) is int and extra >= 0, "Invalid common reserve")
    menu = tm.TANDEM if wide else tm.BUS
    return {p: next((k for k, (lo, hi) in menu.items() if extra - h <= lo and hi <= s - extra), "none")
            for p, (h, s) in points.items() if min(h, s) < extra}


def parse(text, before, after, wide=False, extra=0):
    conditions = WIDE_CONDITIONS if wide else CONDITIONS
    menu = tm.TANDEM if wide else tm.BUS
    header, *rows = text.splitlines()
    require(header.split("\t") == ["pin", "option", "nm", *conditions], "Different timing conditions")
    result = {}
    for row in rows:
        pin, option, nm, *observations = row.split("\t")
        require(pin not in result and pin.endswith("/D") and pin in before and pin in after
                and option in menu and option != "keep" and len(observations) == len(conditions)
                and (option != "buf_tandem" or pin == tr.relocate.EXTRA)
                and 0 <= int(nm) and (option not in LOCAL_LIMITS or int(nm) <= LOCAL_LIMITS[option]),
                "Wrong register, model, measurement count or radius")
        samples = [tuple(map(int, sample.split(","))) for sample in observations]
        require(all(len(s) == 4 for s in samples) and reduce_pin(samples) == before[pin]
                and reduce_pin(samples, 2) == after[pin], "Different joint endpoint limits")
        result[pin] = option, int(nm), samples
    require(result and {p: r[0] for p, r in result.items()} == selected(before, wide, extra), "Different edited pins")
    return result


def certify(text, before, after, wide=False, extra=0):
    menu = tm.TANDEM if wide else tm.BUS
    groups = defaultdict(list)
    misses = []
    for pin, (option, _, samples) in parse(text, before, after, wide, extra).items():
        groups[option].extend(samples)
        _, gain, cost, _ = limits(samples)
        early, late = menu[option]
        if gain < early or cost > late:
            misses.append(pin)
    groups = dict(sorted(groups.items()))
    source = program(groups)
    status, log = proof.kernel(source)
    expected = [f"'ceiling{i}' depends on axioms: [propext, Classical.choice, Quot.sound]" for i in range(len(groups))]
    require(status == 0 and log.splitlines() == expected, "Kernel calibration failed: " + log[:400])
    status, error = proof.kernel(program(groups, True))
    require(status != 0 and error.count("error:") == 1
            and ("Tactic `decide` proved" in error and "is false" in error or
                 "(kernel) application type mismatch" in error and "decide (jointLimits first0 rest0 =" in error),
            "Wrong gain accepted or unrelated control failure: " + error[:300])
    for kind, samples in groups.items():
        b = limits(samples)
        print(f"{kind:16} {len(samples):3} observations   need/gain/cost/room {b}   common extra {peak(b):+d} fs")
    print(len(misses), "edits outside the original effect estimates")
    return {"Certificate.lean": source, "proof.log": log, "control.log": error}


def benchmark(name):
    parent, sha, mode, extra = BENCHMARKS[name]
    require(mode in ("primary", "both", "row"), "Unknown comparison")
    wide, row = mode != "primary", mode == "row"
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file = name + "-calibration.tsv"
    file_record(folder, file, sha)
    before, after = (sh.benchmark(n, wide, row=row) for n in (parent, name))
    return certify((folder / file).read_text(), before, after, wide, extra)


def screen(folder):
    report = read_json(folder / "report.json")
    require(report["bus"] and report["targets_fs"] == sh.TARGETS, "Changed reserves or menu")
    if "row" in report:
        require("networks" in report and report["row"] == sh.regional.profile(), "Different row stress")
    work = tb.directory(report["attempt"])
    file_record(work / "route", "edits.json", report["parent"])
    file_record(folder, "screen.json", report["screen"])
    file_record(folder, "joint.tsv", report["artifacts"]["joint.tsv"])
    receipt = read_json(folder / "screen.json")
    require(receipt["guard_fs"] == report.get("extra_fs", 0), "Changed common reserve")
    file_record(folder, "matrix.tsv", receipt["input_sha256"])
    points = cap.unpack((folder / "joint.tsv").read_text())
    header, *rows = (folder / "matrix.tsv").read_text().splitlines()
    conditions = WIDE_CONDITIONS if "networks" in report else CONDITIONS
    require(header.split("\t") == ["endpoint", *conditions], "Changed joint experiments")
    full = {}
    for row in rows:
        p, *cases = row.split("\t")
        values = [tuple(map(int, case.split(","))) for case in cases]
        require(p not in full and len(values) == len(conditions) and all(len(v) == 2 for v in values),
                "Malformed observation")
        full[p] = values
    require({p: reduce_pin(v) for p, v in full.items()} == points, "Endpoint reductions changed")
    return work, report, points, full


def experiment(before, after, out, create):
    parent, old, first, a = screen(before)
    child, new, last, b = screen(after)
    wide = "networks" in old
    extra = old.get("extra_fs", 0)
    require(wide == ("networks" in new), "Different sets of wire models")
    require(old.get("row") == new.get("row"), "Different launch projections")
    conditions = WIDE_CONDITIONS if wide else CONDITIONS
    request = read_json(child / "request.json")
    edits = read_json(child / "route/edits.json")
    if request.get("protection"):
        # One optional protective pass may change parasitics. Charge it
        # to the same edits. Check that every delay and reset was kept.
        stage = tb.directory(request["parent"])
        file_record(stage, "request.json", request["parent_request_sha256"])
        file_record(stage / "route", "design.odb", request["parent_odb_sha256"])
        file_record(stage / "route", "edits.json", request["parent_edits_sha256"])
        detour.check_protection(stage, child, request)
        request = read_json(stage / "request.json")
    expected = dict(tag=before.name, sha256=digest(before / "report.json"), cells=old["cells"])
    require(request["parent"] == parent.name and request["parent_odb_sha256"] == digest(parent / "route/design.odb")
            and request["mix_screen"] == expected and new["cells"] is None and old["cells"] == selected(first, wide, extra),
            "Missing direct repair with these choices")
    tr.check_mixed(edits, old["cells"])
    distances = {r["pin"]: r["distance_nm"] for r in edits["mixed"]}
    lines = ["\t".join(["pin", "option", "nm", *conditions])]
    for p, opt in sorted(old["cells"].items()):
        values = [",".join(map(str, x + y)) for x, y in zip(a[p], b[p], strict=True)]
        lines.append("\t".join([p, opt, str(distances[p]), *values]))
    text = "\n".join(lines) + "\n"
    files = {"samples.tsv": text, **certify(text, first, last, wide, extra)}
    for name, contents in files.items():
        if create:
            (out / name).write_text(contents)
        require((out / name).read_text() == contents, "Changed calibration artifact")
    unedited = {p: v for p, v in b.items() if p not in distances}
    record = dict(schema="pinwheel.timing-calibration.v1", before=parent.name, after=child.name,
                  inputs={f.name: digest(f / "report.json") for f in (before, after)},
                  request=digest(child / "request.json"), edited=len(distances),
                  untouched_below_target=sorted(p for p in unedited if min(last[p]) < extra),
                  artifacts={k: digest(out / k) for k in files}, qualified_timing=False)
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Different calibration result")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--benchmark", choices=BENCHMARKS)
    parser.add_argument("--before")
    parser.add_argument("--after")
    parser.add_argument("--tag")
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    if args.benchmark:
        require(not any((args.before, args.after, args.tag, args.recheck)), "Use a single benchmark")
        benchmark(args.benchmark)
    else:
        require(args.before and args.after and args.tag, "Specify two joint results and a fresh or existing tag")
        dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        experiment(tb.directory(args.before), tb.directory(args.after), dest, not args.recheck)
