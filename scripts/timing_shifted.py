"""Replay the measured launch groups for the four recorded ideal clock schedules.

Only identical launch and capture vectors can share a minimum. Retain a
lower bound per schedule for all omitted endpoints. The kernel checks the
translated minimum and the strict exclusion of omitted endpoints. The
measurements and their path coverage remain external premises.
"""
import argparse
import hashlib
import json

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_proof as proof
import timing_skew as skew
import timing_skew_load as load

BENCHMARKS = {}


def header(plans):
    """Changing any phase invalidates the aggregation, including an omitted launch."""
    body = json.dumps(list(plans.items()), sort_keys=True).encode()
    return "clock-vectors\t" + hashlib.sha256(body).hexdigest() + "\n"


def classes(plans):
    return sorted(set(zip(*(p["delays_fs"] for p in plans.values()), strict=True)))


def pack(rate, plans, paths, values, scores):
    index = {v: i for i, v in enumerate(classes(plans))}
    result = []
    for mode in load.MODES:
        summary = [rate, mode, "limits"]
        cells = {}
        for ports in paths.values():
            for (m, p), launches in ports.items():
                if mode != m:
                    continue
                for raw, q in launches:
                    key = index[values[q]], index[values[p]]
                    cells[key] = min(raw, cells.get(key, raw))
        require(cells, "No measured phase groups")
        for name in plans:
            rec = scores[name][mode]
            require(type(rec["unqueried_lower_fs"]) is int, "Missing lower bound on omitted paths")
            summary.extend([rec["slack_fs"], rec["unqueried_lower_fs"]])
        result.append(summary)
        result.extend([rate, mode, a, b, value] for (a, b), value in sorted(cells.items()))
    return "".join("\t".join(map(str, row)) + "\n" for row in result)


def unpack(text, plans):
    first, *lines = text.splitlines()
    require(first + "\n" == header(plans), "Different clock schedule")
    count = len(classes(plans))
    bounds, groups = {}, {}
    cases = {(r, m) for r in (5, 6) for m in load.MODES}
    for line in lines:
        rate, mode, kind, *values = line.split("\t")
        k = int(rate), mode
        require(k in cases, "Unexpected timing family")
        if kind == "limits":
            require(len(values) == 2 * len(plans) and k not in bounds, "Bad loaded endpoint bounds")
            bounds[k] = list(map(int, values))
            groups[k] = {}
        else:
            a = int(kind)
            b, raw = map(int, values)
            require(k in bounds and 0 <= a < count and 0 <= b < count and (a, b) not in groups[k],
                    "Unknown or repeated phase group")
            groups[k][a, b] = raw
    require(groups.keys() == cases and all(groups.values()), "Missing launch group measurements")
    return bounds, groups


def verify(text, plans, fast=False):
    vectors = classes(plans)
    limits, groups = unpack(text, plans)
    lines = ["import Pinwheel.Timing.Shifted", "open Pinwheel.Timing.Shifted", "set_option maxRecDepth 16384"]
    expected, results = [], {}
    for i, name in enumerate(plans):
        summary = {}
        for (rate, mode), cells in groups.items():
            guard = load.reserves(rate, plans)[i]
            m, omitted = limits[rate, mode][2*i:2*i+2]
            rows = [(s, vectors[a][i], vectors[b][i]) for (a, b), s in cells.items()]
            sign = 1 if mode == "min" else -1
            require(min(s + sign*(x-y) for s, x, y in rows) == m and omitted > max(guard, m),
                    f"Unconfirmed {mode} result at {name}, {rate}%")
            summary[rate, mode] = m, m - guard
            if fast:
                continue
            key = f"group_{rate}_{mode}_{i}"
            table = ", ".join(f"⟨{v}, {a}, {b}⟩" for v, a, b in rows)
            lines.append(f"def rows_{key} : List Group := [{table}]")
            arg = "true" if mode == "max" else "false"
            expr = f"verifies rows_{key} {arg} ({m}) {guard} ({omitted})"
            if not expected:
                wrong = expr.replace(f"{arg} ({m}) ", f"{arg} ({m+1}) ")
                overlap = expr.removesuffix(f"({omitted})") + f"({max(guard, m)})"
                control = "\n".join(lines) + "\n" + "".join(
                    f"theorem bad{j} : {test} := by decide +kernel\n" for j, test in enumerate((wrong, overlap)))
            lines.extend([f"theorem {key} : {expr} := by decide +kernel", "#print axioms " + key])
            expected.append(f"'{key}' does not depend on any axioms")
        results[name] = summary
        for rate in (5, 6):
            (h, x), (s, y) = (summary[rate, m] for m in load.MODES)
            print(f"{name:9} {rate}% loaded   hold {h:7}   setup {s:7}   least extra {min(x,y):+7} fs")
    if not fast:
        status, log = proof.kernel("\n".join(lines))
        require(status == 0 and log.strip().splitlines() == expected, "Unproved phase translation: " + log[:550])
        code, error = proof.kernel(control)
        require(code and error.count("error:") == error.count("Tactic `decide` proved") == error.count("is false") == 2,
                "Overstated minimum or insufficient pruning bound escaped: " + error[:350])
    return results


def benchmark(name, fast=False):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file = name + "-shifted.tsv"
    file_record(folder, file, BENCHMARKS[name])
    plans = skew.benchmark(name, fast=True)
    return verify((folder / file).read_text(), plans, fast)


def capture(out, sources, size, create):
    plans = skew.benchmark("guard", fast=True)
    text = header(plans)
    inputs = {}
    for rate, tag in zip((5, 6), sources, strict=True):
        directory = tb.directory(tag)
        original, paths, values, scores = load.experiment(directory, rate, size, False, None)
        require(plans == original, "Different phase plans")
        text += pack(rate, plans, paths, values, scores)
        inputs[tag] = digest(directory / "report.json")
    require(len(inputs) == 2, "Expected both derates")
    verify(text, plans)
    path = out / "shifted.tsv"
    if create:
        with path.open("x") as stream:
            stream.write(text)
    require(path.read_text() == text, "Different loaded clock table")
    report = dict(schema="pinwheel.timing-shifted.v1", inputs=inputs, phases=skew.BENCHMARKS["guard"],
                  artifacts={path.name: digest(path)}, physical_change=False, qualified_timing=False)
    if create:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Different measured clock result")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--tag")
    mode.add_argument("--benchmark", choices=BENCHMARKS)
    parser.add_argument("--sources", nargs=2, metavar=("FIVE", "SIX"))
    parser.add_argument("--size", type=int, default=8)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--fast", action="store_true")
    args = parser.parse_args()
    if args.tag:
        require(args.sources and not args.fast, "Need --sources for a full loaded table check")
        capture(tb.directory(args.tag) if args.recheck else tc.fresh(args.tag),
                args.sources, args.size, not args.recheck)
    else:
        require(not args.recheck and not args.sources, "Only use --sources or --recheck with --tag")
        benchmark(args.benchmark, args.fast)
    print("Shifted timing is conditional on invariant paths and delays. No physical clock change.")
