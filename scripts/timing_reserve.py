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


def collateral(cases, sample, inserted):
    """Include measured collateral effects on the unbuffered endpoints.

    A new trial starts from the original parent. Charging the selected
    buffers for the setup cost twice would discard valid solutions.
    Fill those columns with their unchanged original measurements.
    """
    result = {}
    for key, observed in sample.items():
        direct = cases["standard-" + key]
        require(observed.keys() == direct.keys() and inserted <= direct.keys(), "Incomplete feedback")
        result["feedback-" + key] = {p: direct[p] if p in inserted else v for p, v in observed.items()}
    return result


def feedback_cases(cases, work, review, feedback, guard):
    src = read_json(feedback / "report.json")
    child = directory(src["attempt"])
    for name, sha in src["route"]["hashes"].items():
        file_record(child / "route", name, sha)
    file_record(child, "request.json", src["route"]["request_sha256"])
    req = read_json(child / "request.json")
    parent = read_json(review / "report.json")["route"]
    require(req["parent"] == work.name and req["parent_request_sha256"] == parent["request_sha256"]
            and req["parent_odb_sha256"] == parent["hashes"]["design.odb"]
            and req["parent_edits_sha256"] == parent["hashes"]["edits.json"]
            and req["reserve"]["guard_fs"] == guard == src["guard_fs"]
            and not (src["route"]["markers"] or src["route"]["antenna"]), "Unrelated feedback route")
    old_screen = directory(req["reserve"]["tag"])
    file_record(old_screen, "report.json", req["reserve"]["sha256"])
    old = read_json(old_screen / "report.json")
    pins = [r["pin"] for r in read_json(child / "route/edits.json")["pads"]]
    require(old["routable"] and old["attempt"] == work.name and old["guard_fs"] == guard
            and pins == req["pads"] == req["reserve"]["pins"] == old["candidates"]
            and read_json(child / "timing/inputs/plan.json")["inputs"]["/work/implemented.v"]
            == src["route"]["hashes"]["implemented.v"], "Changed previous selection or implementation")
    sample, _ = tg.inputs(child / "timing", feedback)
    require(sample.keys() == {k.removeprefix("standard-") for k in cases
                              if k.startswith(("standard-frozen-", "standard-stock-"))}, "Missing feedback corner")
    return collateral(cases, sample, set(pins))


def screen(out, work, review, host, resistance, trial, guard, *, create, feedback=None):
    cases = measurements(work, review, host, resistance, trial)
    profiles = ["standard"]
    if resistance:
        profiles.append("itf")
    if feedback:
        cases.update(feedback_cases(cases, work, review, feedback, guard))
        profiles.append("feedback")
    require(guard > 0 and all(rows.keys() == next(iter(cases.values())).keys() for rows in cases.values()),
            "Unexpected reserve or endpoints")
    if create:
        tc.screen(out, cases, guard, OPTIONS, profiles)
    record = read_json(out / "screen.json")
    for name, key in (("windows.tsv", "output"), ("matrix.tsv", "input"), ("options.tsv", "options")):
        file_record(out, name, record[key + "_sha256"])
    selected = tc.verify_choices((out / "windows.tsv").read_text(), cases, OPTIONS, guard)
    require(record["guard_fs"] == guard and record["matrix_sha256"] == tc.matrix_hash(cases)
            and record["assumptions_fs"] == {k: list(v) for k, v in OPTIONS.items()}
            and record["counts"] == dict(Counter(selected.values())), "Different reserve calculation")
    references = {k: dict(tag=p.name, sha256=digest(p / "report.json")) for k, p in
                  (("review", review), ("host", host), ("resistance", resistance), ("feedback", feedback)) if p}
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
                  create=False, feedback=refs.get("feedback"))
    require(plan["routable"], "Incomplete or unsupported reserve proposal")
    return dict(tag=name, sha256=digest(root / "report.json"), guard_fs=plan["guard_fs"], pins=plan["candidates"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("attempt", "review", "interface", "tag"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--trial", required=True, type=Path)
    parser.add_argument("--resistance", help="Include the alternate ITF resistance measurement")
    parser.add_argument("--feedback", help="Include untouched endpoints from this earlier reserve trial review")
    parser.add_argument("--guard-ps", type=int, required=True)
    args = parser.parse_args()
    screen(tc.fresh(args.tag), directory(args.attempt), directory(args.review), directory(args.interface),
           directory(args.resistance) if args.resistance else None, args.trial.resolve(), 1000 * args.guard_ps,
           create=True, feedback=directory(args.feedback) if args.feedback else None)
