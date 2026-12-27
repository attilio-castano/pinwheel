"""Use every measured arrival and resistance case to screen further private buffers.

Create a fresh screen with --tag. A route may consume only a complete,
checked list of buffer choices with no unresolved or incompatible endpoints.
"""
import argparse
from collections import Counter
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_closure as tc
import timing_graph as tg
import timing_interface as ti
import timing_resistance as itf

OPTIONS = {name: tc.LOCAL[name] for name in ("keep", "buf_1")}


def directory(name):
    path = tc.BASE / name
    require(path.parent == tc.BASE and path.resolve() == path and path.is_dir(), "Wrong evidence directory")
    return path


def measurements(work, review, host, resistance, trial):
    """Combine stock and original timing with early input and lower resistance."""
    matrix, _ = tg.inputs(work / "timing", review)
    route = read_json(review / "report.json")["route"]
    file_record(work, "request.json", route["request_sha256"])
    for name, sha in route["hashes"].items():
        file_record(work / "route", name, sha)
    early, _, _, _ = ti.evidence(host, work / "timing", review, trial)
    normal = matrix | early
    require(len(normal) == 36, "Missing timing profile")
    data = {"standard": normal}
    if resistance:
        alternate, _ = itf.reopen(work, resistance, matrix, trial, route, early)
        require(alternate.keys() == normal.keys(), "Mismatched resistance cases")
        data["itf"] = alternate
    return {prefix + "-" + k: v for prefix, cases in data.items() for k, v in cases.items()}


def proposal(selected, edits):
    candidates = sorted(pin for pin, option in selected.items() if option == "buf_1")
    protected = {row["net"] for row in edits.get("diodes", [])}
    excluded = {r["pin"] for r in edits["edits"] if r["branch"] in protected} | {tc.CRC, tc.REQUEST}
    unsupported = sorted(pin for pin in candidates if not pin.endswith("/D") or pin in excluded)
    missing = sorted(pin for pin, option in selected.items() if option == "none")
    require(set(selected.values()) <= OPTIONS.keys() | {"none"}, "Unknown buffer plan")
    return dict(candidates=candidates, unsupported=unsupported, missing=missing,
                routable=bool(candidates and not unsupported and not missing and not edits.get("pads")))


def screen(out, work, review, host, resistance, trial, guard, *, create):
    cases = measurements(work, review, host, resistance, trial)
    require(guard > 0 and all(rows.keys() == next(iter(cases.values())).keys() for rows in cases.values()),
            "Unexpected reserve or endpoints")
    if create:
        tc.screen(out, cases, guard, OPTIONS, ("standard", "itf") if resistance else ("standard",))
    record = read_json(out / "screen.json")
    for name, key in (("windows.tsv", "output"), ("matrix.tsv", "input"), ("options.tsv", "options")):
        file_record(out, name, record[key + "_sha256"])
    selected = tc.verify_choices((out / "windows.tsv").read_text(), cases, OPTIONS, guard)
    require(record["guard_fs"] == guard and record["matrix_sha256"] == tc.matrix_hash(cases)
            and record["assumptions_fs"] == {k: list(v) for k, v in OPTIONS.items()}
            and record["counts"] == dict(Counter(selected.values())), "Different reserve calculation")
    references = {k: dict(tag=p.name, sha256=digest(p / "report.json")) for k, p in
                  (("review", review), ("host", host), ("resistance", resistance)) if p}
    result = dict(schema="pinwheel.timing-reserve.v1", attempt=work.name, guard_fs=guard, inputs=references,
                  cases=len(cases), screen=digest(out / "screen.json"), qualified_timing=False,
                  **proposal(selected, read_json(work / "route/edits.json")))
    if create:
        write(out / "report.json", result)
        print(out, record["counts"], "cases", len(cases), "routable", result["routable"])
    require(read_json(out / "report.json") == result, "Changed reserve evidence")
    return result


def verify(name, work, trial):
    root = directory(name)
    report = read_json(root / "report.json")
    refs = {k: directory(v["tag"]) for k, v in report["inputs"].items()}
    plan = screen(root, work, refs["review"], refs["host"], refs.get("resistance"), trial, report["guard_fs"],
                  create=False)
    require(plan["routable"], "Incomplete or unsupported reserve proposal")
    return dict(tag=name, sha256=digest(root / "report.json"), guard_fs=plan["guard_fs"], pins=plan["candidates"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("attempt", "review", "interface", "tag"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--trial", required=True, type=Path)
    parser.add_argument("--resistance", help="Include the alternate ITF resistance measurement")
    parser.add_argument("--guard-ps", type=int, required=True)
    args = parser.parse_args()
    screen(tc.fresh(args.tag), directory(args.attempt), directory(args.review), directory(args.interface),
           directory(args.resistance) if args.resistance else None, args.trial.resolve(), 1000 * args.guard_ps,
           create=True)
