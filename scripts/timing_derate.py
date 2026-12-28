"""Vary propagation derates on the routed graph and challenge the prediction.

Fixed paths need not stay critical. Reweight every clock and data edge,
repeat checked native propagation, and retain endpoint predictions before
direct OpenSTA measurement. Use the edge I/O profile throughout.
"""
import argparse
from fractions import Fraction
from pathlib import Path
import subprocess

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_graph as tg
import timing_interface as ti
import timing_limit as tl
import timing_measure as tm


def reweight(raw, percent, *, terminal="reject"):
    """The stock adapter encodes nonnegative arc extrema with factors 95 and 105.

    Only the alternate resistance adapter admits crossed directional
    values, and only on a measured terminal after the 5% derate orders
    them. Keep that direction for an intact replay. Take their full
    pre-derate hull when mixing different extraction models.
    """
    require(0 <= percent < 100 and terminal in ("reject", "direct", "enclose"), "Invalid derate policy")
    ends = set() if terminal == "reject" else {r.split("\t")[1] for r in raw.splitlines() if r.startswith("e\t")}
    rows = []
    for row in raw.splitlines(keepends=True):
        if row.startswith(("a\t", "c\t")):
            prefix, lo, hi = row.rsplit("\t", 2)
            low, rem1 = divmod(int(lo), 95)
            high, rem2 = divmod(int(hi), 105)
            require(rem1 == rem2 == 0 and min(low, high) >= 0, "Invalid stock arc")
            if low > high:
                require(percent >= 5 and row.startswith("a\t") and prefix.split("\t")[-1] in ends
                        and low * 95 <= high * 105, "Invalid stock arc")
                if terminal == "enclose":
                    low, high = high, low
            row = f"{prefix}\t{low * (100 - percent)}\t{high * (100 + percent)}\n"
        rows.append(row)
    return "".join(rows)


def predict(out, work, review, certificate, budget, tests):
    matrix, hashes = tg.inputs(work / "timing", review)
    record = read_json(certificate / "report.json")
    baseline = read_json(budget / "report.json")
    solver = digest(tb.SOLVER)
    require(record["schema"] == "pinwheel.timing-graph.v1" and baseline["schema"] == tb.SCHEMA
            and baseline["graph"] == digest(certificate / "report.json")
            and record["solver"] == baseline["solver"] == solver
            and record["measurement"] == digest(review / "report.json")
            and record["cases"].keys() == hashes.keys(), "Mismatched graph, budget or chip")
    file_record(budget, "classes.tsv", baseline["table"])
    results = {}
    for value in tests:
        rows, paths = [], []
        for corner in tc.CORNERS:
            key = "stock-" + corner
            where, case = certificate / key, record["cases"][key]
            require(case["sdf"] == hashes[key] and case["transitions"], "Wrong arc export")
            file_record(where, "graph.tsv", case["graph"])
            raw = (where / "graph.tsv").read_text()
            graph = reweight(raw, value)
            if value == 5:
                require(raw == graph, "Stock graph changed")
            run = subprocess.run([tb.SOLVER, "--partition", "/dev/stdin"], input=graph, text=True,
                                 capture_output=True, check=True, timeout=120)
            edges = tb.project(run.stdout, run.stderr, matrix[key].keys(), ["edge"])["edge"]
            rows.extend(corner + "\t" + line for line in run.stderr.splitlines())
            paths.extend(f"{corner}\t{k}\t{h}\t{s}" for k, (h, s) in sorted(edges.items()))
        table = out / f"classes-{value}.tsv"
        table.write_text("\n".join(rows) + "\n")
        path = out / f"endpoints-{value}.tsv"
        path.write_text("\n".join(paths) + "\n")
        worst = tb.query(table, tb.REPLAY["edge"])["worst"]
        if value == 5:
            require(digest(table) == baseline["table"], "Stock partition changed")
        results[str(value)] = dict(table=digest(table), endpoints=digest(path), worst=worst)
        print(value, "percent", [(w[0] / tb.PS, w[1], w[3]) for w in worst], flush=True)
    require(solver == digest(tb.SOLVER), "Solver changed")
    write(out / "forecast.json", dict(schema="pinwheel.derate.v1", solver=solver, attempt=work.name,
          review=record["measurement"], graph=baseline["graph"], interface=baseline["interface"],
          budget=digest(budget / "report.json"), qualified_timing=False, tests=results))


def parse(rows):
    expected = {}
    for line in rows.splitlines():
        corner, pin, h, s = line.split("\t")
        key = corner, pin
        require(key not in expected, "Duplicate derate prediction")
        expected[key] = int(h), int(s)
    return expected


def center(tests, index=None):
    """Find the last passing sample with an upper neighbor, jointly or by mode."""
    require(index in (None, 0, 1), "Unknown timing mode")
    pairs = [tuple(v[0] for v in tests[str(i)]["worst"]) for i in (5, 6, 7, 8)]
    require(all(len(p) == 2 for p in pairs) and
            all(a >= b for v in zip(*pairs, strict=True) for a, b in zip(v, v[1:])),
            "Expected two nonincreasing slack curves")
    for base in (7, 6, 5):
        pair = pairs[base - 5]
        if (min(pair) if index is None else pair[index]) >= 0:
            require(str(base - 1) in tests and str(base + 1) in tests, "Missing adjacent prediction")
            return base
    raise ValueError("Stock derates already fail")


def chords(forecast, tests, base):
    circuits = []
    for value in (base - 1, base, base + 1):
        proof = tests[str(value)]
        for name, key in (("endpoints", "endpoints"), ("classes", "table")):
            file_record(forecast, f"{name}-{value}.tsv", proof[key])
        paths = parse((forecast / f"endpoints-{value}.tsv").read_text())
        minima = tb.query(forecast / f"classes-{value}.tsv", tb.REPLAY["edge"])["worst"]
        for i in range(2):
            require(min(v[i] for v in paths.values()) == minima[i][0] == proof["worst"][i][0],
                    "Partition and prediction disagree")
        circuits.append(paths)
    a, b, c = circuits
    require(a.keys() == b.keys() == c.keys(), "Changed endpoints during sweep")
    return [{k: (a[k][i], b[k][i], c[k][i]) for k in b} for i in range(2)]


def intervals(forecast, tests):
    """Use each mode's own crossing even when the other mode already fails."""
    cache = {}
    for index, mode in enumerate(("hold", "setup")):
        base = center(tests, index)
        if base not in cache:
            cache[base] = chords(forecast, tests, base)
        yield mode, base, cache[base][index]


def challenges(limits):
    """Bracket each first loss at 0.01%, never extrapolating beyond the last sample."""
    return sorted({r["safe_through_bp"] + i for r in limits.values()
                   for i in range(2 if "numerator" in r else 1)})


def boundary(rows, base=7):
    """For a minimum of affine paths, the last chord is a lower bound.
    If the first limiting endpoint is collinear across all three observations,
    its path attained at the middle attains the entire chord. See the timing study.
    """
    require(rows and all(a >= b >= c and b >= 0 and a + c <= 2 * b for a, b, c in rows.values()),
            "Outside the passing, concave interval")
    negative = [(Fraction(b, b - c), k) for k, (a, b, c) in rows.items() if c < 0]
    if not negative:
        return dict(safe_through_bp=100 * (base + 1), pairs=len(rows))
    t, key = min(negative)
    a, b, c = rows[key]
    require(a + c == 2 * b, "Limiting chord is conservative. Refine the sweep")
    return dict(pairs=len(rows), safe_through_bp=100 * base + int(t * 100), corner=key[0], pin=key[1],
                numerator=t.numerator, denominator=t.denominator,
                non_affine=sum(x + z != 2 * y for x, y, z in rows.values()), at_risk=len(negative))


def band(abc, bp, base=7):
    """Return lower and upper slack in hundredths of graph units."""
    a, b, c = abc
    t = bp - 100 * base
    require(0 <= t <= 100 and a + c <= 2 * b, "Invalid secant")
    return (100 - t) * b + t * c, (100 + t) * b - t * a


def compare(predictions, bp, observed, base=7):
    """An agreement tolerance can never mask a change of sign."""
    actual = {(corner, pin): (h, s) for corner, points in observed.items() for pin, (_, h, s) in points.items()}
    result = {}
    for i, mode in enumerate(("hold", "setup")):
        rows = predictions[i]
        require(actual and actual.keys() == rows.keys(), "Missing or unexpected endpoint")
        error, flips = 0, []
        for k, pair in actual.items():
            lo, hi = band(rows[k], bp, base)
            measured = pair[i] * tg.FS * 100
            error = max(error, lo - measured, measured - hi)
            if (lo >= 0 and measured < 0) or (hi < 0 and measured >= 0):
                flips.append(list(k))
        minimum, corner, pin = min((x[i], *k) for k, x in actual.items())
        result[mode] = dict(negative=len({p for (_, p), x in actual.items() if x[i] < 0}),
                            minimum_fs=minimum, corner=corner, pin=pin, sign_changes=flips,
                            max_outside_band_fs=error / (100 * tg.FS))
    return dict(endpoints=len(actual), **result,
                agrees=all(not r["sign_changes"] and r["max_outside_band_fs"] <= 100 for r in result.values()))


def measure(out, work, review, host, forecast, trial, deps):
    ti.evidence(host, work / "timing", review, trial)
    record = read_json(forecast / "forecast.json")
    require(record["schema"] == "pinwheel.derate.v1" and record["attempt"] == work.name
            and record["review"] == digest(review / "report.json") and record["interface"] == digest(host / "report.json")
            and record["solver"] == digest(tb.SOLVER), "Derate forecast for another run")
    limits = {mode: boundary(rows, base) for mode, base, rows in intervals(forecast, record["tests"])}
    tests = challenges(limits)
    jobs = {"d" + str(bp): dict(TIME_DERATING_CONSTRAINT=f"{bp // 100}.{bp % 100:02d}") for bp in tests}
    plan = tl.edge_plan(host, jobs)
    prediction = digest(forecast / "forecast.json")
    prior = dict(prediction=prediction, jobs=jobs, limits=limits)
    if deps:
        write(out / "prior.json", prior)
        ti.stage_inputs(out, host, plan)
        write(out / "inputs/plan.json", plan)
        tm.execute(out, deps, digest(out / "inputs/plan.json"))
    require(read_json(out / "prior.json") == prior, "Prediction changed")
    sha = digest(out / "inputs/plan.json")
    require(tm.validate_files(out, sha) == plan, "Different OpenSTA experiment")
    request, _ = tm.sta.authority(trial)
    data, checks = tm.observations(out, request, tm.stages(work), jobs)
    results, local = {}, {}
    for value in tests:
        # Both modes must be compared at the actual challenge rate. At a whole
        # percent use the preceding chord, including the end of the sweep.
        base = max(5, (value - 1) // 100)
        if base not in local:
            local[base] = chords(forecast, record["tests"], base)
        cases = {c: data[f"d{value}-{c}"] for c in tc.CORNERS}
        results[str(value)] = compare(local[base], value, cases, base)
        print(value, results[str(value)])
    report = dict(schema="pinwheel.derate-test.v1", forecast=prediction, attempt=work.name, plan=sha, results=results,
                  measured=tc.matrix_hash(data), logs={k: c["log_sha256"] for k, c in checks.items()},
                  electrical=max(lim["violations"] for c in checks.values() for lim in c["limits"].values()),
                  qualified_timing=False)
    if deps:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Changed comparison")
    require(not report["electrical"] and all(r["agrees"] for r in results.values()),
            "Derate model divergence or electrical violation")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for key in ("attempt", "review", "tag"):
        parser.add_argument("--" + key, required=True)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--graph", help="Generate forecasts using this graph and --budget")
    group.add_argument("--forecast", help="Check predictions with --trial, --interface and optionally --deps")
    parser.add_argument("--budget")
    parser.add_argument("--interface")
    parser.add_argument("--deps", type=Path, help="Run local STA. Omit when reading a prior validation")
    parser.add_argument("--trial", type=Path)
    args = parser.parse_args()
    work, review = tb.directory(args.attempt), tb.directory(args.review)
    if args.graph:
        require(args.budget and not (args.interface or args.trial or args.deps), "Use an existing graph and budget")
        predict(tc.fresh(args.tag), work, review, tb.directory(args.graph), tb.directory(args.budget), (4, 5, 6, 7, 8))
    else:
        require(args.trial and args.interface and not args.budget, "Supply --interface and --trial")
        measure(tc.fresh(args.tag) if args.deps else tb.directory(args.tag), work, review, tb.directory(args.interface),
                tb.directory(args.forecast), args.trial.resolve(strict=True),
                args.deps.resolve(strict=True) if args.deps else None)
