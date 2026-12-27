"""Predict the last passing whole ps of clock uncertainty and try to falsify it.

Test the same routed design and zero-arrival input experiment. Change only
clock uncertainty, one ps apart around the predicted boundary. The upper
case must actually fail. The lower case must have no negative endpoints.
"""
import argparse
from pathlib import Path
import shutil

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_interface as ti
import timing_measure as tm


def bracket(query):
    """Every path loses exactly one ps of both slacks per extra ps of uncertainty."""
    base = tb.REPLAY["edge"]
    pair = query(base)
    limit = base[1] * tb.PS + min(v[0] for v in pair)
    floor = limit // tb.PS
    require(0 <= floor < base[0], "No testable uncertainty boundary")
    profiles = {}
    for name, ps in (("floor", floor), ("above", floor + 1)):
        worst = query((base[0], ps, *base[2:]))
        require(min(v[0] for v in worst) == limit - ps * tb.PS, "Wrong margin translation")
        profiles[name] = dict(uncertainty_ps=ps, hold=list(worst[0]), setup=list(worst[1]))
    return limit, profiles


def derive(host, profiles):
    plan = read_json(host / "inputs/plan.json")
    source = [t for t in plan["tasks"] if t["name"].startswith("edge-")]
    require(sorted(t["name"] for t in source) == sorted("edge-" + c for c in tc.CORNERS),
            "Incomplete zero-arrival tasks")
    jobs = []
    for name, data in profiles.items():
        for t in source:
            env = t["env"]
            require(env["CLOCK_UNCERTAINTY_CONSTRAINT"] == "0.25" and env["_SDC_IN"] == "/work/edge.sdc"
                    and "PINWHEEL_HOLD" not in env, "Unexpected clock or I/O assumptions")
            ps = data["uncertainty_ps"]
            jobs.append(dict(t, name=name + t["name"][4:],
                             env=dict(env, CLOCK_UNCERTAINTY_CONSTRAINT=f"{ps // 1000}.{ps % 1000:03d}")))
    return dict(plan, tasks=jobs)


def compare(original, observed, profiles):
    result = {}
    for name, predicted in profiles.items():
        measured = {k: v for k, v in observed.items() if k.startswith(name + "-")}
        require(measured.keys() == {name + "-" + c for c in tc.CORNERS}, "Wrong clock test cases")
        delta = (predicted["uncertainty_ps"] - tb.STOCK[1]) * 1000
        residual = [0, 0]
        for key, values in measured.items():
            old = original["edge-" + key.split("-", 1)[1]]
            require(old.keys() == values.keys(), "Changed endpoint coverage")
            for pin, (_, h, s) in values.items():
                residual[0] = max(residual[0], abs(h + delta - old[pin][1]))
                residual[1] = max(residual[1], abs(s + delta - old[pin][2]))
        result[name] = tc.summarize(measured)
        result[name]["max_shift_error_fs"] = residual
        for mode in ("hold", "setup"):
            value = result[name][mode + "_fs"]
            guess = predicted[mode][0]
            require((value < 0) == (guess < 0) and abs(value * tb.tg.FS - guess) <= 100 * tb.tg.FS,
                    "Predicted and measured extrema disagree")
        minimum = min(result[name][k] for k in ("hold_fs", "setup_fs"))
        require((minimum >= 0) == (name == "floor") and max(residual) <= 10,
                "Uncertainty test did not reproduce predicted boundary")
    return result


def evidence(work, review, host, budget, trial, out, deps=None):
    original, _, _, data = ti.evidence(host, work / "timing", review, trial)
    metrics = read_json(budget / "report.json")
    require(metrics["schema"] == tb.SCHEMA and metrics["solver"] == digest(tb.SOLVER)
            and metrics["interface"] == digest(host / "report.json") and tb.summary(metrics)["passed"],
            "Use the checked, passing budget for these interface cases")
    file_record(budget, "classes.tsv", metrics["table"])

    def query(params):
        return tb.query(budget / "classes.tsv", params)["worst"]

    limit, predicted = bracket(query)
    plan = derive(host, predicted)
    # Save predictions before the independent timer sees the new settings.
    forecast = dict(budget=digest(budget / "report.json"), input_matrix=data["matrix"],
                    limit_ps=limit / tb.PS, predicted=predicted)
    if deps:
        write(out / "forecast.json", forecast)
        root = out / "inputs"
        root.mkdir()
        (out / "results").mkdir()
        for path, sha in plan["inputs"].items():
            if Path(path).parent == Path("/work"):
                name = Path(path).name
                shutil.copyfile(host / "inputs" / name, root / name)
                file_record(root, name, sha)
        write(root / "plan.json", plan)
        tm.execute(out, deps, digest(root / "plan.json"))
    require(read_json(out / "forecast.json") == forecast, "Different prior prediction")
    sha = digest(out / "inputs/plan.json")
    require(tm.validate_files(out, sha) == plan, "Changed uncertainty trial")
    request, _ = tm.sta.authority(trial)
    measured, checks = tm.observations(out, request, read_json(work / "route/edits.json")["edits"], predicted)
    require(all(not lim["violations"] for c in checks.values() for lim in c["limits"].values()),
            "Electrical failure in uncertainty trial")
    results = compare(original, measured, predicted)
    record = dict(schema="pinwheel.uncertainty.v1", forecast=digest(out / "forecast.json"),
                  attempt=work.name, matrix=tc.matrix_hash(measured), plan=sha, observed=results,
                  logs={k: c["log_sha256"] for k, c in checks.items()}, qualified_timing=False)
    if deps:
        write(out / "report.json", record)
    require(read_json(out / "report.json") == record, "Changed clock test measurements")
    print(out, "predicted boundary (ps)", forecast["limit_ps"], results)
    return record


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("attempt", "review", "interface", "budget", "tag"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--trial", required=True, type=Path)
    parser.add_argument("--deps", type=Path, help="Run locally, omit to inspect a saved trial")
    args = parser.parse_args()
    evidence(tb.directory(args.attempt), tb.directory(args.review), tb.directory(args.interface),
             tb.directory(args.budget), args.trial.resolve(), tc.fresh(args.tag) if args.deps else tb.directory(args.tag),
             args.deps.resolve() if args.deps else None)
