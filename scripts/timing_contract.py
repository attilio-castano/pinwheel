"""Combine measured and projected host tests into one conditional launch interval.

Alignment stays mandatory. Variable offsets apply to data and reset with a
4 ns maximum. The 5% and 6% loaded projections, selected-slot controls and
mixed-arc 5% checks keep distinct driver, load and resistance assumptions.
No claim about unmeasured combinations, placement or physical qualification.
"""
import argparse
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_graph as tg
import timing_interface as ti
import timing_load as load
import timing_mixed as mix
import timing_networks as networks
import timing_region as region
import timing_slots as slots
import timing_stress as stress

BENCHMARKS = {
    "skew": "c07b2c2eba9a8b0c66f2abb80c6c27b7e693d260cbe2b78defb43cca9bd24556",
}
HEADER = ["rate", "profile", "corner", "hold", "setup", *slots.PORTS]
CASES = {(r, p, c) for r in (5, 6) for p in load.PROFILES for c in tc.CORNERS}


def parse(text):
    header, *lines = text.splitlines()
    require(header.split("\t") == HEADER, "Different launch columns")
    rows = {}
    for line in lines:
        r, profile, corner, *values = line.split("\t")
        key = int(r), profile, corner
        require(key in CASES and key not in rows and len(values) + 3 == len(HEADER), "Unexpected loaded case")
        h, s, *holds = map(int, values)
        require(min(holds) >= h - 5, "A port beats the chip hold minimum")
        rows[key] = h, s, dict(zip(slots.PORTS, holds, strict=True))
    require(rows.keys() == CASES, "Missing a loaded clock or port measurement")
    return rows


def benchmark(name):
    path = name + "-contract.tsv"
    root = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file_record(root, path, BENCHMARKS[name])
    return parse((root / path).read_text()), stress.parse(stress.benchmark(name)), mix.parse(networks.benchmark(name))


def inputs(samples, loaded, measured, mixed, guard=25, mixed_guard=1, six_guard=0):
    """Normalize to zero clock charge and period, then debit each family's reserve."""
    require(min(guard, mixed_guard, six_guard) >= 0, "Negative timing reserve")
    rows, pads = measured
    require(len(rows) == 198 and len(pads) == 135 and loaded.keys() == CASES, "Incomplete chip tests")
    g = mixed_guard * tb.PS
    chip, channels = region.inputs(mixed, samples, 5)
    chip = {key: (h - g, s - g) for key, (h, s) in chip.items()}
    profiles = {key: (0, [v - g for v in vals]) for key, (_, vals) in channels.items()}
    for (rate, driver, corner), (h, s, holds) in loaded.items():
        pvt = corner.split("-", 1)[1]
        if rate == 5:
            require(rows[driver, corner] == (h, s) and pads[driver, corner][0] == min(holds.values()),
                    "Different reference measurements")
        target = (guard if rate == 5 else six_guard) * 1000
        chip[rate, driver, corner] = ((h + 250000 - target) * tg.FS, (s - 19750000 - target) * tg.FS)
        for pin, early in holds.items():
            key = pvt, pin
            reference = samples[slots.SELECTED][key][0]
            profiles[key][1].append((early + 250000 - target - reference) * tg.FS)
    # Keep the 126 remaining chip cases and the original launch checks.
    # Even for loaded ports the recorded 4 ns allowance must still hold.
    target = guard * 1000
    for (driver, corner), (h, s) in rows.items():
        if driver not in load.PROFILES:
            chip[5, driver, corner] = ((h + 250000 - target) * tg.FS, (s - 19750000 - target) * tg.FS)
    controls = [((h + 250000 - target) * tg.FS, s * tg.FS) for h, s in pads.values()]
    require(len(chip) == 312 and sum(len(h) for _, h in profiles.values()) == 1326,
            "Different chip or input coverage")
    return chip, profiles, controls


def envelope(samples, same_row, data, prove):
    chip, profiles, controls = data
    bounds = region.limits(samples, same_row, chip, profiles, controls)
    spreads = slots.envelope(samples, same_row)
    launches = list(controls)
    for key, (base, holds) in profiles.items():
        (early, *_), (_, late, *_) = spreads[key]
        launches.extend((v + early * tg.FS - base, (4000000 - late) * tg.FS) for v in holds)
    stress.native(chip.values(), launches)
    require(bounds == (min(h for h, _ in chip.values()), max(-s for _, s in chip.values()),
                       max(-h for h, _ in launches), min(s for _, s in launches)), "Wrong joint interval")
    if prove:
        region.certify(samples, same_row, chip, profiles, bounds, controls)
    return bounds


def compare(name, *, prove=False, period=20000, uncertainty=250, jitter=100, offset=0,
            guard=25, mixed_guard=1, six_guard=0):
    samples = slots.benchmark()
    data = inputs(samples, *benchmark(name), guard, mixed_guard, six_guard)
    passed = {}
    for same in (True, False):
        area = "row" if same else "all"
        bounds = envelope(samples, same, data, prove)
        pair = region.window(bounds, period, uncertainty, 0, jitter)
        h, c, l, r = bounds
        margins = dict(hold=h - uncertainty * tb.PS, setup=(period - uncertainty) * tb.PS - c,
                       early=(offset - uncertainty - jitter) * tb.PS - l, late=r - (offset + jitter) * tb.PS)
        passed[area] = min(margins.values()) >= 0
        require(passed[area] == bool(pair and pair[0] <= offset * tb.PS <= pair[1]), "Wrong offset decision")
        span = "empty" if not pair else f"[{pair[0] / tb.PS:+.8f}, {pair[1] / tb.PS:+.8f}]"
        detail = "   ".join(f"{k} {v / tb.PS:+.6f}" for k, v in margins.items())
        print(f"{name:9} {area:3}  {'PASS' if passed[area] else 'FAIL'}   {detail}   {span}")
    return passed


def table(five, six):
    lines = ["\t".join(HEADER)]
    for rate, folder in ((5, five), (6, six)):
        report = read_json(folder / "report.json")
        require(rate == report["derate_pct"] and "slots" not in report and "early_fs" not in report,
                "Need aligned observations at both rates")
        for r, profile, corner in sorted(CASES):
            if rate != r:
                continue
            key = profile + "-" + corner
            path = folder / "results" / (key + ".log")
            file_record(path.parent, path.name, report["logs"][key])
            raw = path.read_text()
            points, ports = tc.read_case(raw), ti.ports(raw)
            h, s = (min(v[i] for v in points.values()) for i in (1, 2))
            lines.append("\t".join(map(str, [r, profile, corner, h, s, *(ports[p][1] for p in slots.PORTS)])))
    return "\n".join(lines) + "\n"


def capture(run, name, out, trial, assets, create):
    """Reconcile the portable summaries with the specific integrated run and both loaded matrices."""
    def folder(prefix):
        return tb.directory(prefix + "-" + run)

    combined, wires = (folder(x) for x in ("stress", "networks"))
    summary, graph = (read_json(f / "report.json") for f in (combined, wires))
    require(summary["attempt"] == graph["attempt"] == run and summary["cases"] == 198, "Different design")
    for src, record, path, expected in ((combined, summary, "stress.tsv", stress.benchmark(name)),
                                         (wires, graph, "limits.tsv", networks.benchmark(name))):
        file_record(src, path, record["artifacts"][path])
        require((src / path).read_text() == expected, "Different portable table")
    output, resistance, five, six = (folder(x) for x in ("output", "itf", "load", "loaded6"))
    for f in (output, five):
        file_record(f, "report.json", summary["evidence"][f.name])
    work, host, pads = load.verified_inputs(output, resistance, trial)
    require(work.name == run, "Different layout")
    windows = read_json(pads / "prediction.json")["forecasts"]["stress"]["ports"]
    load.slot_profile(windows, "all", 100000, 0)
    for rate, ref in ((5, five), (6, six)):
        load.challenge(work, host, output, resistance, assets, trial, ref, None, rate=rate)
    raw = table(five, six)
    loaded = parse(raw)
    samples = slots.benchmark()
    data = inputs(samples, loaded, stress.parse(stress.benchmark(name)), mix.parse(networks.benchmark(name)))
    for same in (True, False):
        envelope(samples, same, data, prove=True)
    path = out / "contract.tsv"
    if create:
        with path.open("x") as stream:
            stream.write(raw)
    require(path.read_text() == raw, "Different launch data")
    report = dict(schema="pinwheel.timing-contract.v1", attempt=run, benchmark=name, gds=summary["gds"],
                  inputs={f.name: digest(f / "report.json") for f in (combined, wires, five, six)},
                  slots=slots.SHA, artifacts={path.name: digest(path)}, qualified_timing=False)
    if create:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Changed launch sources")
    print(run, len(loaded), "loaded cases", report["artifacts"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--benchmark", choices=BENCHMARKS)
    mode.add_argument("--capture", choices=sorted(stress.BENCHMARKS.keys() & networks.BENCHMARKS.keys()))
    parser.add_argument("--run", help="Physical attempt with complete local measurements")
    parser.add_argument("--tag")
    parser.add_argument("--assets", type=Path)
    parser.add_argument("--trial", type=Path)
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--fast", action="store_true", help="Run the native intersections without elaborating proofs")
    parser.add_argument("--require", choices=("row", "all"), help="Fail if the selected interval excludes this offset")
    knobs = dict(period=20000, uncertainty=250, jitter=100, offset=0, guard=25, mixed_guard=1, six_guard=0)
    for key, default in knobs.items():
        parser.add_argument("--" + key.replace("_", "-") + "-ps", type=int, dest=key, help=f"Default {default} ps")
    args = parser.parse_args()
    settings = {k: getattr(args, k) for k in knobs if getattr(args, k) is not None}
    files = (args.run, args.tag, args.assets, args.trial)
    if args.capture:
        require(all(files) and not (settings or args.require or args.fast), "Supply only the run, tag and sources")
        out = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        capture(args.run, args.capture, out, args.trial.resolve(strict=True), args.assets.resolve(strict=True),
                not args.recheck)
        return
    require(not (any(files) or args.recheck), "Unexpected sources with portable benchmark")
    print("Joint allowances after reserves in ps. Row and all refer to borrowed launch locations.")
    print(knobs | settings)
    results = compare(args.benchmark, prove=not args.fast, **(knobs | settings))
    require(not args.require or results[args.require], "Outside the requested timing region")


if __name__ == "__main__":
    main()
