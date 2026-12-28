"""Test ideal clock phases on guard-03 against launch-group minima from OpenSTA.

Keep the original timing inputs, SPEFs and propagated clocks. Only the
reporter changes. For a fixed endpoint and a set of launches with identical
phases, translating the whole group translates its minimum. A bound from
the unfiltered result avoids querying endpoints that provably cannot lose
the requested reserve or determine the chip-wide minimum. The translation
assumes invariant delays and slews. It does not implement clock changes.
"""
import argparse
from collections import defaultdict
from pathlib import Path
import re

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_interface as ti
import timing_load as load
import timing_measure as tm
import timing_phase as phase
import timing_select as select
import timing_skew as skew

MODES = ("min", "max")
PORTS = {"ena", "rst_n"} | {f"{kind}[{i}]" for kind in ("ui_in", "uio_in") for i in range(8)}


def vectors(clocks, names, plans):
    """Partition every launch once, preserving the full vector across schedules."""
    require(names == ["origin", *sorted(set(clocks.values()))], "Changed terminal clock names")
    ids = {n: i for i, n in enumerate(names)}
    grouped = defaultdict(list)
    values = {p: (0,) * len(plans) for p in PORTS}
    for reg, leaf in sorted(clocks.items()):
        require(re.fullmatch(r"(?:engine\.(?:core|frontend)\.)?_[0-9]+_", reg), "Unexpected register name")
        v = tuple(x["delays_fs"][ids[leaf]] for x in plans.values())
        require(v and min(v) >= 0, "Nonnegative terminal delays required")
        values[reg + "/Q"] = values[reg + "/D"] = v
        grouped[v].append(reg + "/Q")
    groups = {"ports": sorted(PORTS)}
    for i, key in enumerate(sorted(grouped)):
        groups[f"q{i}"] = grouped[key]
    return groups, values


def bounds(matrix, values, targets):
    """For each policy, bound the actual minimum on the full matrix from above.

    The original winning hold path still exists. Even without knowing the
    winning setup launch, it can't improve by more than the capture shift.
    Every hold path stays above h - capture, every setup above s + capture
    - maxLaunch. Include equality and all possible misses in the probe.
    """
    zero = (0,) * len(targets)
    peak = tuple(map(max, zip(*values.values(), strict=True)))
    require(len(peak) == len(targets) and min(peak) >= 0, "Incomplete clock vector")
    upper = {m: [None] * len(targets) for m in MODES}
    for rows in matrix.values():
        for pin, (start, h, s) in rows.items():
            end = values.get(pin, zero)
            require(pin in values or pin in load.PORTS, "Unknown timing endpoint")
            for i, a in enumerate(values[start]):
                for m, u in (("min", h + a - end[i]), ("max", s + end[i])):
                    if upper[m][i] is None or u < upper[m][i]:
                        upper[m][i] = u
    cut = {m: tuple(map(max, limits, targets)) for m, limits in upper.items()}
    skipped = {m: [None] * len(targets) for m in MODES}
    needed = {}
    for key, rows in matrix.items():
        tests = {m: set() for m in MODES}
        for pin, (_, h, s) in rows.items():
            end = values.get(pin, zero)
            for m, lower in (("min", [h - b for b in end]),
                             ("max", [s + b - a for a, b in zip(peak, end, strict=True)])):
                if any(x <= y for x, y in zip(lower, cut[m], strict=True)):
                    require(pin.endswith("/D"), "Need a separate output probe")
                    tests[m].add(pin)
                else:
                    for i, x in enumerate(lower):
                        if skipped[m][i] is None or x < skipped[m][i]:
                            skipped[m][i] = x
        if any(tests.values()):
            needed[key] = tests
    return needed, upper, skipped


def probe(original, groups, cases):
    """An exact-name launch partition and per-case lists of register endpoints."""
    end = '    puts "PINWHEEL_ELECTRICAL_COMPLETE $corner"'
    require(original.count(end) == 1, "Unexpected end of probe")
    lines = []
    for group, pins in groups.items():
        lines.append("    set launch(%s) {%s}" % (group, " ".join(pins)))
    for key, modes in sorted(cases.items()):
        require(re.fullmatch(r"[a-zA-Z0-9_-]+", key), "Unexpected case name")
        for mode in MODES:
            lines.append("    set capture(%s,%s) {%s}" % (key, mode, " ".join(sorted(modes[mode]))))
    lines.append(r"""    proc check_names {expected objects} {
        set seen {}
        foreach obj $objects {lappend seen [get_full_name $obj]}
        if {[lsort $seen] ne [lsort $expected]} {error "Different phase path pins"}
    }
    set case_id $::env(PINWHEEL_PHASE_CASE)
    foreach mode {min max} {
        set endpoints $capture($case_id,$mode)
        if {![llength $endpoints]} {continue}
        set dest [get_pins $endpoints]
        check_names $endpoints $dest
        foreach id [lsort [array names launch]] {
            set sources $launch($id)
            if {$id eq "ports"} {
                set pins [get_ports $sources]
                set filter [list -from $pins]
            } else {
                set pins [get_pins $sources]
                set filter [list -through $pins]
            }
            check_names $sources $pins
            set paths [find_timing_paths -corner $corner -path_delay $mode {*}$filter -to $dest \
                -unique_paths_to_endpoint -endpoint_path_count 1 -group_path_count 20000]
            puts "PINWHEEL_PHASE\t$mode\t$id\t[llength $paths]"
            foreach path $paths {
                if {[$path is_unconstrained]} {error "Unconstrained phase query"}
                set a [get_full_name [get_property $path startpoint]]
                set b [get_full_name [get_property $path endpoint]]
                puts "PINWHEEL_PHASE_PATH\t$a\t$b\t[get_property $path slack]"
            }
        }
    }""")
    return original.replace(end, "\n".join([*lines, end]))


def read_groups(text, groups, tests, original):
    """Reconcile the union of group minima with the unfiltered timer in integer fs."""
    lines = iter(line.split("\t") for line in text.splitlines() if line.startswith("PINWHEEL_PHASE"))
    owner = {pin: name for name, pins in groups.items() for pin in pins}
    paths = {}
    for mode, idx in zip(MODES, (1, 2), strict=True):
        if not tests[mode]:
            continue
        for group, sources in sorted(groups.items()):
            fields = next(lines, [])
            require(len(fields) == 4 and fields[:3] == ["PINWHEEL_PHASE", mode, group],
                    f"Missing timing group {mode} {group}")
            count, seen, allowed = int(fields[-1]), set(), set(sources)
            require(0 <= count <= len(tests[mode]), "Impossible path count")
            for _ in range(count):
                fields = next(lines, [])
                require(len(fields) == 4 and fields[0] == "PINWHEEL_PHASE_PATH", "Missing grouped path")
                _, start, pin, value = fields
                require(start in allowed and pin in tests[mode] and pin not in seen, "Invalid grouped path")
                seen.add(pin)
                paths.setdefault((mode, pin), []).append((tc.fs(value), start))
        for pin in tests[mode]:
            rows = paths.get((mode, pin), [])
            baseline = original[pin]
            require(rows and min(rows)[0] == baseline[idx], f"Different group minimum at {mode} {pin}")
            if mode == "min":
                require(any(x == baseline[idx] and owner[q] == owner[baseline[0]] for x, q in rows), "Lost the winning hold group")
    require(next(lines, None) is None, "Unexpected phase records")
    return paths


def inputs(rate):
    """Pin the replay, full layout, original timer plan and measured endpoint matrix."""
    tag = f"slots{rate}-all-250-guard-03"
    replay = tb.directory("replay-pins-guard-03")
    file_record(replay, "report.json", skew.REPLAY)
    record = read_json(replay / "report.json")
    file_record(tb.directory("views-guard-03"), "design.gds", record["gds"])
    source, review = tb.directory(tag), tb.directory("guard-review-03")
    for directory in (source, review):
        file_record(directory, "report.json", record["inputs"][directory.name])
    report = read_json(source / "report.json")
    slots = report["slots"]
    require(report["attempt"] == record["attempt"] == "guard-03" and report["derate_pct"] == rate
            and slots["region"] == "all" and slots["offset_fs"] == 250000 and slots["jitter_fs"] == 100000,
            "Expected the +250 ps all-location loaded test")
    plan = tm.validate_files(source, report["plan"])
    expected = {f"{p}-{c}" for p in load.PROFILES for c in tc.CORNERS}
    require(len(plan["tasks"]) == len(expected) == 72 and report["logs"].keys() == expected
            and {t["name"] for t in plan["tasks"] if t["probe"] == "select.tcl"} == expected,
            "Incomplete loaded plan")
    matrix = {}
    for key, sha in report["logs"].items():
        name = key + ".log"
        file_record(source / "results", name, sha)
        matrix[key] = tc.read_case((source / "results" / name).read_text())
    require(tc.matrix_hash(matrix) == report["matrix"], "Changed original endpoint matrix")
    clocks = phase.clock_leaves(tb.directory(record["attempt"]), review)
    return source, plan, matrix, clocks, record["gds"]


def batch(out, source, plan, groups, tests, matrix, deps):
    """Rerun only cases with a pending query. Keep all 6,051 baseline values in each log."""
    create = deps is not None
    root = out / "inputs"
    if create:
        out.mkdir()
        ti.stage_inputs(out, source, plan)
    text = probe((source / "inputs/select.tcl").read_text(), groups, tests)
    script = root / "select.tcl"
    if create:
        script.write_text(text)
    require(script.read_text() == text, "Changed phase probe")
    tasks = []
    for t in plan["tasks"]:
        if t["name"] in tests:
            tasks.append(dict(t, env=dict(t["env"], PINWHEEL_PHASE_CASE=t["name"])))
    expected = dict(plan, tasks=tasks, inputs={**plan["inputs"], "/work/select.tcl": digest(script)})
    if create:
        write(root / "plan.json", expected)
        tm.execute(out, deps, digest(root / "plan.json"))
    sha = digest(root / "plan.json")
    require(tm.validate_files(out, sha) == expected, "Changed phase timing inputs")
    logs, paths = {}, {}
    for key, queries in tests.items():
        log = out / "results" / (key + ".log")
        original = (source / "results" / log.name).read_text()
        updated = log.read_text()
        require(tc.read_case(updated) == matrix[key] and select.arrivals(updated) == select.arrivals(original)
                and updated.count("PINWHEEL_ELECTRICAL_COMPLETE ") == 1 and "PINWHEEL_ELECTRICAL_ERROR" not in updated,
                f"New measurement disagrees with the original on {key}")
        paths[key] = read_groups(updated, groups, queries, matrix[key])
        logs[key] = digest(log)
    return dict(plan=sha, logs=logs), paths


def score(paths, values, plans, targets, upper, skipped, full):
    """Minimize after translating. A first winning path alone gives an optimistic result."""
    results = {}
    for i, (name, target) in enumerate(zip(plans, targets, strict=True)):
        outcomes = {}
        for m, sign in zip(MODES, (1, -1), strict=True):
            checked = []
            for case, pins in paths.items():
                for (mode, pin), launches in pins.items():
                    if mode != m:
                        continue
                    b = values[pin][i]
                    shifted, base, q = min((raw + sign * (values[q][i] - b), raw, q) for raw, q in launches)
                    checked.append((shifted, case, q, pin, base, min(launches)[0]))
            if not full and not checked:
                continue
            slack, case, q, pin, before, winner = min(checked)
            bound = skipped[m][i]
            if full:
                require(slack <= upper[m][i] and (bound is None or max(target, slack) < bound),
                        "Probe missed a possible minimum or failing endpoint")
            failed = [(key, p) for value, key, _, p, *_ in checked if value < target]
            outcomes[m] = dict(slack_fs=slack, target_fs=target, gap_fs=slack - target, case=case, start=q, pin=pin,
                               before_fs=before, original_min_fs=winner, launch_fs=values[q][i],
                               capture_fs=values[pin][i], miss_count=len(failed), checked=len(checked),
                               failing_pins=sorted({p for _, p in failed}),
                               newly_winning=sum(a > b for *_, a, b in checked),
                               unqueried_lower_fs=bound if full else None)
        results[name] = outcomes
    return results


def experiment(out, rate, size, pilot, deps):
    require(1 <= size <= 32, "Use between one and 32 measurements per worker")
    source, plan, matrix, clocks, gds = inputs(rate)
    names, _ = skew.decode(skew.fixture("guard"))
    plans = skew.benchmark("guard", fast=True)
    groups, values = vectors(clocks, names, plans)
    targets = [(25000 if rate == 5 else 0) + (v["target_fs"] if rate == 6 or v["uniform"] else 0)
               for v in plans.values()]
    queries, upper, skipped = bounds(matrix, values, targets)
    keys = sorted(queries)
    if pilot:
        keys = [k for k in keys if k.startswith("base_heavy_muxpads-MAX-")]
    require(keys, "Empty phase experiment")
    print(f"{len(groups)} groups in {len(keys)} cases out of 72. Pilot {pilot}.", flush=True)
    batches, paths = {}, {}
    for i in range(0, len(keys), size):
        name = f"part-{1 + i//size:02d}"
        tests = {k: queries[k] for k in keys[i:i+size]}
        print(name, len(tests), "cases", sum(len(d) for t in tests.values() for d in t.values()), "queries", flush=True)
        batches[name], measurements = batch(out / name, source, plan, groups, tests, matrix, deps)
        paths.update(measurements)
    require(set(paths) == set(keys), "Incomplete group coverage")
    scores = score(paths, values, plans, targets, upper, skipped, not pilot)
    for name, modes in scores.items():
        print(name, "sample" if pilot else "all", {m: x["slack_fs"] for m, x in modes.items()}, "fs")
    report = dict(schema="pinwheel.timing-skew-load.v1", rate=rate, gds=gds, source=source.name,
                  replay=skew.REPLAY, phases=skew.BENCHMARKS["guard"], groups=len(groups), pilot=pilot,
                  matrix=tc.matrix_hash(matrix), cases=len(keys), batches=batches, scores=scores,
                  paths=sum(len(rows) for p in paths.values() for rows in p.values()),
                  qualified_timing=False, physical_change=False)
    if deps is not None:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Different loaded phase result")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--rate", required=True, type=int, choices=(5, 6))
    parser.add_argument("--size", type=int, default=8)
    parser.add_argument("--pilot", action="store_true", help="Only the heavy primary MAX mux-pad cases")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--dependencies", type=Path)
    mode.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    experiment(tb.directory(args.tag) if args.recheck else tc.fresh(args.tag),
               args.rate, args.size, args.pilot, args.dependencies)
    print("Fixed timer delays with ideal clock translation. Layout and actual clocks are unchanged.")


if __name__ == "__main__":
    main()
