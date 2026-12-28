"""Use actual passive buffer sites to bound any uniform reserve before routing.

Relax the placement problem. Ignore power stripes and competition for
space. Permit every quoted buffer whose radius can reach a contiguous
four-site footprint. Leave the six special bank moves unconstrained.
The kernel verifies the timing result conditional on the supplied price
groups. The DEF, LEF, grid enumeration and grouping are checked in Python.
"""
import argparse
from bisect import bisect_left
from collections import defaultdict
from pathlib import Path
import re

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_measure as tm
import timing_proof as proof
import timing_readback as tr
import timing_route_worker as worker
import timing_shield as sh

BENCHMARKS = {
    "drive": "1c05cf07a7c55d7f20fe1694017d07e5346f8fe338424cfebc204838f32f268f",
}
RESERVED = {*tr.relocate.BANK, tr.relocate.EXTRA, tr.relocate.WORD}
REGISTERS = [p for p in cap.pin_names() if p.endswith("/D")]


def centers(fillers):
    """All possible passive buffer centers before competition or rail blockages."""
    free = worker.Sites(fillers, []).free
    rows = defaultdict(list)
    n = worker.CELL_SITES["buf_1"]
    for (x, y), (_, orient) in free.items():
        if all(free.get((x + i * worker.SITE, y), (None, None))[1] == orient for i in range(1, n)):
            rows[y + worker.HEIGHT // 2].append(x + n * worker.SITE // 2)
    require(rows, "No candidate footprints")
    for row in rows.values():
        row.sort()
    return dict(sorted(rows.items()))


def nearest(rows, point):
    """The best candidate in each row is its first center on either side of D."""
    x, y = point
    best = None
    for ry, xs in rows.items():
        dy = abs(y - ry)
        if best is None or dy < best:
            i = bisect_left(xs, x)
            cost = dy + min(abs(u - x) for u in xs[max(0, i - 1):i + 1])
            best = cost if best is None else min(best, cost)
    return best


def distances(def_path, lef_path):
    _, cells = tr.def_components(def_path)
    widths = tr.widths_nm(lef_path.read_text())
    require(widths[b"sg13cmos5l_buf_1"] == worker.CELL_SITES["buf_1"] * worker.SITE, "Buffer size changed")
    passive = {}
    for n, (kind, body) in cells.items():
        if kind.decode() in tr.PASSIVE and not n.startswith(b"pw_tail_"):
            x, y, orient = re.search(rb"\+ PLACED \( (\d+) (\d+) \) (\w+) ;", body).groups()
            passive[n.decode()] = int(x), int(y), widths[kind], orient.decode()
    rows = centers(passive)
    pins = {p: nearest(rows, tr.d_xy(cells[p[:-2].encode()])) for p in REGISTERS}
    return pins, len(passive), sum(map(len, rows.values()))


def pack(pins):
    require(pins.keys() == set(REGISTERS) and all(type(v) is int and v >= 0 for v in pins.values()), "Wrong pins or nm")
    return "".join(f"{p}\t{pins[p]}\n" for p in REGISTERS)


def benchmark(name):
    root = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file = name + "-sites.tsv"
    file_record(root, file, BENCHMARKS[name])
    raw = (root / file).read_text()
    pins = {p: int(nm) for p, nm in (row.split("\t") for row in raw.splitlines())}
    require(pack(pins) == raw, "Incomplete or noncanonical geometry")
    return sh.benchmark(name, True, row=True), pins


def groups(points, pins):
    require(points.keys() == set(cap.pin_names()) and pins.keys() == set(REGISTERS), "Different pin sets")
    result = defaultdict(dict)
    for p, pair in points.items():
        if p not in pins:
            prices = ("keep",)
        else:
            d = 0 if p in RESERVED else pins[p]
            prices = tuple(k for k in tm.TANDEM if k not in worker.LOCAL_LIMITS or worker.LOCAL_LIMITS[k] >= d)
        result[prices][p] = pair
    return [(rows, {k: tm.TANDEM[k] for k in options}) for options, rows in sorted(result.items())]


def source(parts, limit, wrong=False):
    code = f"import {cap.MODULE}\nopen Pinwheel.Timing.Reserve\n"
    tests, rules = [], []
    for i, (rows, menu) in enumerate(parts):
        name = f"Zone{i}"
        (g, _), (u, _) = cap.bounds(rows, menu)
        body = cap.render(rows, g, u, menu).split("\n", 1)[1].split("#print axioms", 1)[0]
        code += f"namespace {name}\n{body}\nend {name}\n"
        tests.append(f"attainable (listed {name}.choices) g (flatten {name}.groups)")
        rules.append(f"({name}.reserveLimits g).1")
    if wrong:
        code += f"def requested (g : Nat) : Prop := {' ∧ '.join(tests)}\n"
    return code + f"""
theorem reach (g : Nat) :
    ({' ∧ '.join(tests)}) ↔ (g : Int) ≤ {limit} := by
  rw [{', '.join(rules)}]
  omega

#print axioms reach
""" + (f"""
theorem overclaim : requested {limit + 1} := by
  unfold requested
  rw [reach]
  decide +kernel
""" if wrong else "")


def check(points, pins, guard, prove=True):
    require(guard >= 0, "Negative extra reserve")
    parts = groups(points, pins)
    limit, pin = min(cap.bounds(rows, menu)[0] for rows, menu in parts)
    if prove:
        status, log = proof.kernel(source(parts, limit))
        require(status == 0 and log.strip() == "'reach' depends on axioms: [propext, Classical.choice, Quot.sound]",
                "Site proof failed: " + log[:400])
        # Reduce to the frontier and ask for one more fs on the same menus.
        small = [({p: rows[p] for p in cap.partition(rows)}, menu) for rows, menu in parts]
        status, log = proof.kernel(source(small, limit, True))
        require(status != 0 and log.count("error:") == 1 and "Tactic `decide` proved" in log and "is false" in log,
                "Unverified 1 fs control: " + log[:400])
    plan = {p: option for rows, menu in parts for p, option in cap.native(rows, guard, menu).items()}
    require(plan.keys() == points.keys() and ("none" not in plan.values()) == (guard <= limit),
            "Site and reserve limits disagree")
    return limit, pin, plan


def geometry(work, timing):
    name = "sg13cmos5l_stdcell.lef"
    file_record(timing.parent / "inputs", name, tr.extraction.LEF["sg13cmos5l_stdcell/lef/" + name])
    return distances(work / "route/design.def", timing.parent / "inputs" / name)


def preflight(work, timing, shield):
    """Reject only a requested radius that fails even in the relaxed placement."""
    report = read_json(tb.directory(shield) / "report.json")
    require(report["attempt"] == work.name and report["cells"], "No repair for this parent")
    pins, _, _ = geometry(work, timing)
    for p, kind in report["cells"].items():
        if p not in RESERVED and kind in worker.LOCAL_LIMITS:
            limit = worker.LOCAL_LIMITS[kind]
            require(pins[p] <= limit, f"{p} needs {kind} within {limit} nm, nearest passive footprint {pins[p]} nm")


def capture(name, table, review, timing, out, create):
    report = read_json(review / "report.json")
    work = tb.directory(report["attempt"])
    route = work / "route"
    row = read_json(table / "report.json")
    require(row["attempt"] == work.name and row.get("row") == sh.regional.profile()
            and row["targets_fs"] == sh.TARGETS and row["artifacts"]["joint.tsv"] == sh.ROW[name],
            "Different geometry and row benchmark")
    file_record(table, "joint.tsv", sh.ROW[name])
    file_record(route, "design.def", report["route"]["hashes"]["design.def"])
    require(tr.check(work, timing) == report["route"], "Wrong parent geometry")
    pins, count, candidates = geometry(work, timing)
    path = out / "sites.tsv"
    if create:
        with path.open("x") as stream:
            stream.write(pack(pins))
    require(path.read_text() == pack(pins), "Changed distance table")
    record = dict(schema="pinwheel.timing-sites.v1", attempt=work.name, review=digest(review / "report.json"),
                  source=digest(table / "report.json"), parent=report["route"]["hashes"]["design.def"], row=sh.ROW[name], passive_cells=count,
                  candidates=candidates, reserved=sorted(RESERVED), artifacts={path.name: digest(path)},
                  qualified_timing=False)
    if create:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Changed placement data")
    return sh.benchmark(name, True, row=True), pins


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--benchmark", choices=BENCHMARKS)
    mode.add_argument("--capture", choices=sh.ROW)
    parser.add_argument("--review")
    parser.add_argument("--row")
    parser.add_argument("--tag")
    parser.add_argument("--timing", type=Path)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--extra-fs", type=int, default=0, help="Common reserve above the three targets")
    parser.add_argument("--fast", action="store_true", help="Run the native screen without kernel proofs")
    parser.add_argument("--require-fit", action="store_true")
    args = parser.parse_args()
    local = (args.row, args.review, args.tag, args.timing)
    if args.capture:
        require(all(local), "Supply row, review, tag and timing inputs")
        dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        points, pins = capture(args.capture, tb.directory(args.row), tb.directory(args.review),
                               args.timing.resolve(strict=True), dest, not args.recheck)
    else:
        require(not (any(local) or args.recheck), "Unexpected local sources")
        points, pins = benchmark(args.benchmark)
    limit, pin, plan = check(points, pins, args.extra_fs, prove=not args.fast)
    failures = [p for p, k in plan.items() if k == "none"]
    print("Ceiling with independent reachable prices (fs)", limit, pin)
    print("Requested extra (fs)", args.extra_fs, "edits", sum(k not in ("keep", "none") for k in plan.values()),
          "uncovered", len(failures))
    for p in failures[:5]:
        print(p, "residual hold/setup (fs)", points[p], "nearest passive center (nm)", pins.get(p))
    print("Optimistic screen. Site competition, net changes and routed delays remain to be checked.")
    require(not args.require_fit or not failures, "Reserve exceeds reachable prices")


if __name__ == "__main__":
    main()
