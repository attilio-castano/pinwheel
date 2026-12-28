"""Compile a verified graph into path classes, then query budgets in native Lean.

Query a tracked --benchmark or build with --graph and the corresponding --attempt, --interface and
--trial. Use --review for a derivative. Query with --query and a saved
tag, without any CAD tools or raw observations. CLI time arguments are ps.
All comparisons use unrounded integers. Physical delays and slew are fixed.
"""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess
import time

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_closure as tc
import timing_graph as tg
import timing_interface as ti

SOLVER = tc.ROOT / ".lake/build/bin/timing_graph"
SCHEMA = "pinwheel.boundary.v1"
PS = 1000 * tg.FS
STOCK = (20000, 250, 4000, 4000, 4000, 4000)
REPLAY = dict(stock=STOCK, early=(20000, 250, 200, 4000, 200, 4000), edge=(20000, 250, 0, 4000, 200, 4000))
# Counts include both endpoint transitions. Two D pins have only external launches.
COUNTS = {(s, d): n for s in ("internal", "rst_n", "ena") for d, n in (("register", 12074), ("port", 24))}
COUNTS.update({(f"ui_in[{i}]", "register"): n for i, n in enumerate((872, 400, 34, 2, 2, 34, 34, 34))})
BENCHMARKS = {
    "frozen": "2c497bd0fc3e5f4224c2f67798c1cd9bb2441817e99289cbaa7ecf0f9ce6d047",
    "protect": "ea0cd11e648469fa6edadc0963d3cf9aea5dde98466dc053b9b83fc16be42af6",
    "margin": "b93eba10199a5707d1c35cae630ea59a33e81de135e6bdb8262ecc9205d8684b",
    "return": "36ca19e674f97d207865755c316d6d66e4efaf898ddbc264273197c73337a76a",
    "aperture": "111c29b2b997924962ee5c74ac867b93265efa146751180c34694e66b4bb7aae",
    "drive": "61310de2f57224d1b0f0555905e309380d70d99cd0bf6b9d83934ecf32b4d06f",
    "shield": "bdfb01cdc720dee41af4bb71a3782bb545e1f250003fc5c3dabd005d102c8a04",
    "widen": "c3c7320c1d5e2e1c94a1aee27c34187d0356331c4826d0dd2e499c98afd764e4",
    "skew": "279093e97ec2aa7742efe1d1d94cab6c7b654f0fc65bc43db92dfc657792711e",
    "guard": "5dabf05da38ba5dca425ecc7e02c5c76768eda59e31b188744a6fe0901480aee",
}


def benchmark(name):
    """Small fixed-arc regression inputs, independent of any local run or binary."""
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file_record(folder, name + ".tsv", BENCHMARKS[name])
    return folder / (name + ".tsv")


def directory(name):
    p = tc.BASE / name
    require(p.parent == tc.BASE and p.resolve() == p and p.is_dir(), "Invalid tag")
    return p


def changes(params, key):
    """Independent check of the Lean translation, in raw graph units."""
    p, u, i, j, o, q = params
    src, dst = key
    h = 250 - u + (i - 4000 if src != "internal" else 0) + (o - 4000 if dst == "port" else 0)
    s = 250 - u + p - 20000 - (j - 4000 if src != "internal" else 0) - (q - 4000 if dst == "port" else 0)
    return h * PS, s * PS


def unpack(lines):
    result = {}
    for line in lines.splitlines():
        src, dst, n, h, hp, hs, s, sp, ss = line.split("\t")
        key = src, dst
        require(key not in result and COUNTS.get(key) == int(n), "Missing or repeated path class")
        result[key] = ((int(h), hp, hs), (int(s), sp, ss))
    require(result.keys() == COUNTS.keys(), "Incomplete path classes")
    return result


def project(raw, limits, pins, profiles):
    """Verify class minima and project endpoint slack for selected I/O profiles."""
    seen, counts = set(), Counter()
    winners, check = {}, {k: {} for k in profiles}
    shifts = {k: {key: changes(REPLAY[k], key) for key in COUNTS} for k in profiles}
    for line in raw.splitlines():
        group, dest, pin, edge, h, hs, s, ss = line.split("\t")
        key = group, dest
        ident = group, pin, edge
        require(ident not in seen and key in COUNTS and edge in ("0", "1") and pin in pins
                and (dest == "register") == pin.endswith("/D"), "Wrong endpoint group")
        require((hs.endswith("/Q") and ss.endswith("/Q")) if group == "internal" else group == hs == ss,
                "Unexpected launch")
        seen.add(ident)
        counts[key] += 1
        h, s = int(h), int(s)
        current = (h, pin + "@" + edge, hs), (s, pin + "@" + edge, ss)
        old = winners.get(key, current)
        winners[key] = tuple(min(a, b, key=lambda r: r[0]) for a, b in zip(old, current, strict=True))
        for k, results in check.items():
            dh, ds = shifts[k][key]
            hh, sn = results.get(pin, (h + dh, s + ds))
            results[pin] = min(hh, h + dh), min(sn, s + ds)
    require(counts == COUNTS and winners == unpack(limits), "Incorrect class minimum or witness")
    require(all(data.keys() == pins for data in check.values()), "Lost endpoint in projection")
    return check


def compare(raw, limits, targets):
    """Check the count, witness and minimum, and every held-out endpoint."""
    require(targets.keys() == REPLAY.keys(), "Incomplete comparison")
    check = project(raw, limits, targets["stock"].keys(), targets)
    summary = {}
    for case, data in check.items():
        actual = targets[case]
        require(data.keys() == actual.keys(), "Lost endpoint in replay")
        record = {}
        for i, mode in enumerate(("hold", "setup")):
            deltas = {k: values[i] - actual[k][i + 1] * tg.FS for k, values in data.items()}
            signs = sorted(k for k, values in data.items() if (values[i] < 0) != (actual[k][i + 1] < 0))
            record[mode] = dict(endpoints=len(data), max_abs_delta_fs=max(map(abs, deltas.values())) / tg.FS,
                                sign_changes=signs, outside_10fs=sum(abs(d) > 10 * tg.FS for d in deltas.values()),
                                minimum=min(row[i] for row in data.values()))
        summary[case] = record
    return summary


def query(table, params, *, show=False):
    start = time.monotonic()
    command = [SOLVER, "--budget", table, *(str(1000 * p) for p in params)]
    raw = subprocess.run(command, check=True, capture_output=True, text=True, timeout=10).stdout
    timing_ms = (time.monotonic() - start) * 1000
    rows = table.read_text().splitlines()
    require(len(rows) == len(tc.CORNERS) * len(COUNTS), "Incomplete table")
    origins, bounds, seen = [[], []], {}, set()
    for row, result in zip(rows, raw.splitlines(), strict=True):
        corner, src, dst, n, h, hp, hs, s, sp, ss = row.split("\t")
        key = src, dst
        require(corner in tc.CORNERS and COUNTS.get(key) == int(n) and (corner, key) not in seen, "Class changed")
        seen.add((corner, key))
        dh, ds = changes(params, key)
        eh, es = int(h) + dh, int(s) + ds
        lhs, rhs, limit = result.split("\t")[4::3]
        expected = [corner, src, dst, n, str(eh), hp, hs, str(es), sp, ss, limit]
        require(result.split("\t") == expected, "Budget translation disagrees with native result")
        origins[0].append((int(lhs), corner, hs, hp))
        origins[1].append((int(rhs), corner, ss, sp))
        if src == "internal":
            require(limit == "-", "Unexpected external constraint")
        else:
            require(int(limit) == params[2] * PS - eh, "Incorrect earliest input bound")
            bounds[src] = max(bounds.get(src, int(limit)), int(limit))
    pair = [min(v) for v in origins]
    if show:
        print("Fixed-arc model. All times in ps. No physical qualification.")
        for mode, (score, corner, launch, pin) in zip(("Hold", "Setup"), pair, strict=True):
            print(f"{mode} {score / PS:+.8f}   {corner}   {launch} -> {pin}")
        print("Earliest permitted arrival at each used input for zero hold slack")
        for name, value in sorted(bounds.items()):
            print(f"{name:10} {value / PS:+.8f}")
        print(f"Native query including process start {timing_ms:.2f} ms")
    return dict(worst=pair, earliest=bounds, native_ms=timing_ms)


def build(out, work, review, certificate, interface, trial, *, create=True):
    """Check a new table or rederive an existing one without changing it."""
    matrix, hashes = tg.inputs(work, review)
    hosts, _, _, host = ti.evidence(interface, work, review, trial)
    source = read_json(certificate / "report.json")
    solver = digest(SOLVER)
    require(source["measurement"] == digest(review / "report.json") and source["solver"] == solver
            and source["cases"].keys() == hashes.keys() and source["matrix_sha256"] == host["original"],
            "Wrong graph or native executable")
    before = None if create else read_json(out / "report.json")
    cases, rows = {}, []
    for corner in tc.CORNERS:
        name = "stock-" + corner
        folder, record = certificate / name, source["cases"][name]
        require(record["transitions"] and record["sdf"] == hashes[name], "Rebuild with --transitions")
        for k in ("graph", "replay", "exhaustive"):
            file_record(folder, k + ".tsv", record[k])
        tg.same_extrema((folder / "replay.tsv").read_text(), (folder / "exhaustive.tsv").read_text())
        start = time.monotonic()
        proc = subprocess.run([SOLVER, "--partition", folder / "graph.tsv"], check=True, capture_output=True,
                              text=True, timeout=120)
        elapsed = time.monotonic() - start
        raw = out / (corner + ".tsv")
        if create:
            raw.write_text(proc.stdout)
        else:
            require(raw.read_text() == proc.stdout, "Different endpoint partition")
            elapsed = before["cases"][corner]["native_seconds"]
        targets = {"stock": matrix[name], **{k: hosts[k + "-" + corner] for k in ti.PROFILES}}
        compared = compare(proc.stdout, proc.stderr, targets)
        rows.extend(corner + "\t" + line for line in proc.stderr.splitlines())
        cases[corner] = dict(paths=digest(raw), native_seconds=elapsed, compared=compared)
        if create:
            print(corner, f"{elapsed:.2f} s", flush=True)
    table = out / "classes.tsv"
    text = "\n".join(rows) + "\n"
    if create:
        table.write_text(text)
    else:
        require(table.read_text() == text, "Different path minima or witnesses")
    probes = {}
    for scenario, params in REPLAY.items():
        probe = query(table, params)
        if not create:
            probe["native_ms"] = before["profiles"][scenario]["native_ms"]
        for idx, mode in enumerate(("hold", "setup")):
            require(probe["worst"][idx][0] == min(r["compared"][scenario][mode]["minimum"] for r in cases.values()),
                    "Aggregate does not reproduce full query")
        probes[scenario] = probe
    require(digest(SOLVER) == solver, "Solver changed")
    result = dict(schema=SCHEMA, solver=solver, graph=digest(certificate / "report.json"),
                  interface=digest(interface / "report.json"), table=digest(table), cases=cases,
                  profiles=probes, qualified_timing=False)
    if create:
        write(out / "report.json", result)
        print(out, "table", result["table"])
    else:
        require(json.loads(json.dumps(result)) == before, "Changed profile replay or measurement")
    return result


def summary(data):
    """Measure errors on every endpoint. Report any sign mismatch, however small."""
    require(data["cases"].keys() == set(tc.CORNERS), "Incomplete path partitions")
    report = {}
    for profile in REPLAY:
        for mode in ("hold", "setup"):
            rows = [value["compared"][profile][mode] for value in data["cases"].values()]
            require(all(r["endpoints"] == 6051 for r in rows), "Lost budget endpoints")
            report[profile + "-" + mode] = dict(
                endpoints=sum(r["endpoints"] for r in rows), minimum_ps=min(r["minimum"] for r in rows) / PS,
                max_abs_delta_fs=max(r["max_abs_delta_fs"] for r in rows),
                outside_10fs=sum(r["outside_10fs"] for r in rows),
                sign_changes=sum(len(r["sign_changes"]) for r in rows))
    # Fail on large deviations even if they have not yet flipped a sign.
    # This is an empirical replay check, never a timing margin.
    ok = all(v["minimum_ps"] >= 0 and v["sign_changes"] == 0 and
             v["max_abs_delta_fs"] <= 100 for v in report.values())
    return dict(profiles=report, passed=ok)


def saved(folder, params):
    record = read_json(folder / "report.json")
    require(record["schema"] == SCHEMA and record["qualified_timing"] is False
            and record["solver"] == digest(SOLVER), "Rebuild the table with the current executable")
    file_record(folder, "classes.tsv", record["table"])
    return query(folder / "classes.tsv", params, show=True)


def compare_benchmarks(custom=None):
    """Replay chip variants side by side under identical external assumptions."""
    presets = {"stock": STOCK, "edge": REPLAY["edge"], "zero": (20000, 250, 0, 4000, 0, 4000)}
    print("Fixed arcs, times in ps. Input and output minimums are relative to the macro clock.")
    for label, params in (presets if custom is None else {"custom": custom}).items():
        p, u, i, j, o, q = params
        print(f"\n{label}   period {p}   uncertainty {u}   input [{i}, {j}]   output [{o}, {q}]")
        print("design        hold (ps)     setup (ps)   limit   controlling path")
        for name in BENCHMARKS:
            h, s = query(benchmark(name), params)["worst"]
            kind, (_, corner, launch, pin) = ("hold", h) if h[0] <= s[0] else ("setup", s)
            print(f"{name:10} {h[0] / PS:12.6f} {s[0] / PS:14.6f}   {kind:5}   "
                  f"{launch} -> {pin}  {corner}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--tag")
    group.add_argument("--benchmark", choices=BENCHMARKS, help="Query a portable chip fixture")
    group.add_argument("--compare", action="store_true", help="Compare all chip fixtures at matched budgets")
    parser.add_argument("--attempt")
    parser.add_argument("--review")
    parser.add_argument("--graph")
    parser.add_argument("--interface")
    parser.add_argument("--trial", type=Path)
    parser.add_argument("--query", action="store_true", help="Read a saved table, provide budget in integer ps")
    params = ("period", "uncertainty", "min_input", "max_input", "min_output", "max_output")
    for key in params:
        parser.add_argument("--" + key.replace("_", "-") + "-ps", type=int)
    args = parser.parse_args()
    values = [getattr(args, k + "_ps") for k in params]
    if args.query or args.benchmark or args.compare:
        require(not any([args.attempt, args.graph, args.interface, args.review, args.trial]),
                "Do not mix a table query with build arguments")
        params = [x if x is not None else y for x, y in zip(values, STOCK, strict=True)]
        if args.compare:
            compare_benchmarks(params if any(v is not None for v in values) else None)
        elif args.benchmark:
            query(benchmark(args.benchmark), params, show=True)
        else:
            saved(directory(args.tag), params)
    else:
        require(args.attempt and args.graph and args.interface and args.trial and all(v is None for v in values),
                "Supply --attempt, --graph, --interface and --trial when building")
        work = directory(args.attempt)
        build(tc.fresh(args.tag), work / "timing" if args.review else work,
              directory(args.review) if args.review else work, directory(args.graph),
              directory(args.interface), args.trial.resolve())
