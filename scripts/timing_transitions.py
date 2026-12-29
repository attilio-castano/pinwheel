"""Export transition-specific cell delays that the SDF representation can merge.

Run only on the checked graph inputs, on an isolated copy. A sidecar is
admitted only if every independently measured endpoint still matches.
"""
import argparse
from collections import Counter
from pathlib import Path
import re
import shutil

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_closure as tc
import timing_measure as tm

SCHEMA = "pinwheel.transitions.v2"

# Use the pinned OpenSTA timing graph after all timing updates. Record each
# transition of every arc set on pins with a non-unate arc, including any
# disabled conditional arcs. The diagnostic does not change the STA graph.
DUMP = r"""
    set fp [open /results/$::env(PINWHEEL_SDF).edges w]
    foreach inst [get_cells *] {
        set relevant {}
        set candidates [sta::instance_edges $inst]
        foreach edge $candidates {
            if {[llength [$edge timing_arcs]] >= 4} {
                dict set relevant [get_full_name [[$edge from] pin]] 1
            }
        }
        if {[dict size $relevant] == 0} {continue}
        foreach edge $candidates {
            set src [get_full_name [[$edge from] pin]]
            if {![dict exists $relevant $src]} {continue}
            set dst [get_full_name [[$edge to] pin]]
            # A true conditional can disable the whole default edge even
            # when each of its individual transitions looks enabled.
            set fallback [expr {[$edge is_disabled_cond_default] ? 1 : 0}]
            set tied [expr {[$edge is_disabled_constant] ? 1 : 0}]
            foreach arc [$edge timing_arcs] {
                set d [$edge arc_delay_strings $arc 0 9]
                if {[llength $d] != 2} {error "Expected early and late delays"}
                set disabled [sta::timing_arc_disabled $edge $arc]
                puts $fp [join [list $src $dst [$arc from_edge] [$arc to_edge] $disabled $fallback $tied {*}$d] "\t"]
            }
        }
    }
    close $fp
"""


def read_edges(path, fixed_conditions):
    """Reconstruct the enabled polarities for the three checked cell families.

    is_disabled_constant is true even when just one polarity is disabled.
    In particular a mux with one fixed input can still exercise its default
    arc. Use this flag for the whole edge only when all side inputs are known.
    """
    directions = {"^": 0, "v": 1}
    seen, active, counts = set(), {}, Counter()
    for line in path.read_text().splitlines():
        src, dst, src_edge, dst_edge, disabled, fallback, tied, early, late = line.split("\t")
        flags = (disabled, fallback, tied)
        require(all(f in ("0", "1") for f in flags) and src_edge in directions and dst_edge in directions
                and all(re.fullmatch(r"\d+\.\d{9}", v) for v in (early, late)),
                "Unexpected timing arc")
        u, v = (src, directions[src_edge]), (dst, directions[dst_edge])
        seen.add((src, dst))
        counts[u, v] += 1
        a, b = int(early.replace(".", "")) * 95, int(late.replace(".", "")) * 105
        require(0 <= a <= b, "Unexpected cell delay")
        if disabled == fallback == "0" and (tied == "0" or src not in fixed_conditions):
            active.setdefault((u, v), []).append((a, b))
    # For these CMOS5L mux/XOR/XNOR inputs the positive and negative
    # conditional arcs plus the non-unate set give two of each polarity.
    require(seen and all(counts[(a, i), (b, j)] == 2 for a, b in seen for i in (0, 1) for j in (0, 1)),
            "Unexpected or incomplete conditional transitions")
    return seen, active


def probe():
    token = "        write_sdf -digits 9 /results/$::env(PINWHEEL_SDF).sdf"
    require(tm.probe().count(token) == 1, "Probe changed")
    return tm.probe().replace(token, DUMP)


def validate(folder, sha, source, cases):
    """Verify identical tasks, tools and timing inputs except for the arc dump."""
    plan = tm.validate_files(folder, sha)
    expected = read_json(source / "inputs/plan.json")
    tm.check_plan(expected, True)
    expected["tasks"] = [t for t in expected["tasks"] if t["name"] in cases]
    target = folder / "inputs/alternate.tcl"
    require(target.read_text() == probe(), "Changed transition export")
    expected["inputs"]["/work/alternate.tcl"] = digest(target)
    require(plan == expected and len(plan["tasks"]) == len(cases), "Different transition analysis")


def stage(out, work, hashes, corner=None):
    """Prepare the transition export without starting the timing worker."""
    plan = read_json(work / "inputs/plan.json")
    root = out / "inputs"
    root.mkdir()
    (out / "results").mkdir()
    for name, sha in plan["inputs"].items():
        if Path(name).parent == Path("/work"):
            base = Path(name).name
            shutil.copyfile(work / "inputs" / base, root / base)
            file_record(root, base, sha)
    require((root / "alternate.tcl").read_text() == tm.probe(), "Unexpected probe")
    plan["tasks"] = [t for t in plan["tasks"] if t["name"] in hashes and
                     (not corner or t["name"] == "stock-" + corner)]
    require(len(plan["tasks"]) == (1 if corner else 9), "Wrong transition cases")
    (root / "alternate.tcl").write_text(probe())
    plan["inputs"]["/work/alternate.tcl"] = digest(root / "alternate.tcl")
    write(root / "plan.json", plan)
    return plan, digest(root / "plan.json")


def run(out, work, review, deps, corner=None):
    import timing_graph as tg

    matrix, hashes = tg.inputs(work, review)
    plan, plan_sha = stage(out, work, hashes, corner)
    tm.execute(out, deps, plan_sha)
    validate(out, plan_sha, work, {task["name"] for task in plan["tasks"]})
    cases = {}
    for task in plan["tasks"]:
        key = task["name"]
        log = out / "results" / (key + ".log")
        require(tc.read_case(log.read_text()) == matrix[key], f"Measurement changed at {key}")
        data = log.with_suffix(".edges")
        # The graph reader also has the constant cone and resolves any
        # conditional defaults when compiling the corresponding SDF.
        seen, active = read_edges(data, set())
        cases[key] = dict(sdf=hashes[key], edges=digest(data), log=digest(log),
                          pairs=len(seen), active=len(active))
    write(out / "report.json", dict(schema=SCHEMA, plan=plan_sha, cases=cases,
                                     matrix_sha256=tc.matrix_hash(matrix), qualified_timing=False))
    print(out, len(cases), "transition exports")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--attempt", required=True)
    parser.add_argument("--review")
    parser.add_argument("--corner", choices=tc.CORNERS)
    parser.add_argument("--deps", required=True, type=Path)
    args = parser.parse_args()
    work = tc.BASE / args.attempt
    review = tc.BASE / args.review if args.review else work
    for item in (work, review):
        require(item.resolve() == item and item.parent == tc.BASE, "Invalid physical directory")
    run(tc.fresh(args.tag), work / "timing" if args.review else work, review, args.deps.resolve(), args.corner)
