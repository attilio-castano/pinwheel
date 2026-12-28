"""Check setup and hold against absolute host input intervals on guard-03.

Supply SDC-equivalent input delays in integer fs relative to the macro
clock, including the host's in-model spread and launch error. Keep both
polarities inside the interval. The macro retains 250 ps clock uncertainty,
the fixed driver and load models, and a 20 ns period. Different slew,
loads, extraction or timing constraints require new measurements.
"""
import argparse
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_closure as tc
import timing_contract as gate
import timing_graph as tg
import timing_interface as ti
import timing_load as load
import timing_replay as replay
import timing_slots as slots
import timing_stress as stress

ORDER = [(pvt, pin) for pvt in tc.PVT for pin in slots.PORTS]
HEADER = "corner\tinput\tearliest_fs\tlatest_fs"
# Once earliest rise and fall are set to the same arrival, split and
# stress are identical, as are mux and muxstress. Verify on the actual SDC.
REPEATS = {"split": "stress", "mux": "muxstress"}
CASES = [(group, c) for group in stress.GROUPS if group not in REPEATS for c in tc.CORNERS]
BENCHMARKS = {
    "guard": "20de48fb1e967bb7bc5dfc3f862993aa903299384eeddc7715d4e5ff13368579",
}


def parse(text):
    header, *lines = text.splitlines()
    require(header == HEADER, "Expected " + HEADER)
    rows = {}
    for line in lines:
        pvt, pin, a, b = line.split("\t")
        key = pvt, pin
        require(key in ORDER and key not in rows and len(a) <= 16 and len(b) <= 16,
                "Invalid or repeated arrival row")
        early, late = int(a), int(b)
        require((a, b) == (str(early), str(late)) and early <= late, "Expected ordered integer fs bounds")
        rows[key] = early, late
    require(rows.keys() == set(ORDER), "Need all nine inputs in all three corners")
    return rows


def render(rows):
    require(rows.keys() == set(ORDER), "Incomplete timing profile")
    return HEADER + "\n" + "".join(f"{p}\t{k}\t{rows[p,k][0]}\t{rows[p,k][1]}\n" for p, k in ORDER)


def projected(scope, offset, jitter):
    """Synthesize a test vector from the borrowed host data, in whole ps."""
    require(scope in ("row", "all", "selected") and jitter >= 0, "Invalid location or jitter")
    samples = slots.benchmark()
    if scope == "selected":
        samples = {slots.SELECTED: samples[slots.SELECTED]}
    bounds = slots.envelope(samples, scope == "row")
    return {key: (first[0]+(offset-jitter)*1000, last[1]+(offset+jitter)*1000)
            for key, (first, last) in bounds.items()}


def table(text, measured):
    """Read the original per-input timings and reconcile their worst paths."""
    rows = {}
    ends = set(stress.capacity.pin_names())
    for line in text.splitlines():
        d, corner, *fields = line.split("\t")
        key = d, corner
        require(key in CASES and key not in rows and len(fields) == 3 * len(slots.PORTS),
                "Repeated or incomplete direct input case")
        current = {}
        for i, pin in enumerate(slots.PORTS):
            ref, hold, end = fields[3*i:3*i+3]
            require(end in ends, "Different input destination")
            current[pin] = int(ref), int(hold), end
        direct, controls = measured
        least = min(h for _, h, _ in current.values())
        require(least >= direct[key][0] - 5 and (key not in controls or least == controls[key][0]),
                "Changed direct hold report")
        rows[key] = current
    require(rows.keys() == set(CASES), "Incomplete direct hold coverage")
    return rows


def model(name, text):
    samples = slots.benchmark()
    source = gate.benchmark(name)
    rows = table(text, source[1])
    chip, profiles, _ = gate.inputs(samples, *source)
    # Raw pad offset controls do not apply to absolute times. Reprice
    # every remaining measured launch at its actual former SDC minimum.
    for (d, corner), ports in rows.items():
        for pin, (ref, hold, _) in ports.items():
            base, checks = profiles[corner.split("-", 1)[1], pin]
            require(base == 0, "Expected an absolute time origin")
            checks.append((hold - ref + 250000 - 25000) * tg.FS)
    require(len(rows) == 108 and sum(len(v) for _, v in profiles.values()) == 2298, "Changed coverage")
    return chip, profiles, []


def benchmark(name):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    path = name + "-arrivals.tsv"
    file_record(folder, path, BENCHMARKS[name])
    return model(name, (folder / path).read_text())


def thresholds(data):
    """Round inward only for the proposed integer-fs interface."""
    return {k: (-((min(holds) - base - 250*tb.PS) // tg.FS), 4000000)
            for k, (base, holds) in data[1].items()}


def check(data, rows, prove, show=True):
    require(parse(render(rows)) == rows, "Bad input vector")
    # Both entries in the channel encode the same supplied span.
    samples = {slots.SELECTED: {k: span * 2 for k, span in rows.items()}}
    peak, cycle, lo, hi = gate.envelope(samples, True, data, prove)
    hold, setup = peak - 250*tb.PS, 19750*tb.PS - cycle
    early, late = -lo - 250*tb.PS, hi
    windows = thresholds(data)

    def differences(k):
        a, b = rows[k]
        first, last = windows[k]
        return a - first, last - b

    bad = [k for k in ORDER if min(differences(k)) < 0]
    require(tuple(min(differences(k)[i] for k in ORDER) for i in range(2))
            == (early // tg.FS, late // tg.FS), "Different limit using whole fs")
    passed = min(hold, setup, early, late) >= 0
    if show:
        print(f"312 fixed checks after reserves: hold {hold/tb.PS:+.8f}, setup {setup/tb.PS:+.8f} ps.")
        print(f"2,298 input checks: early {early/tb.PS:+.8f}, room to 4 ns {late/tb.PS:+.8f} ps.")
        for k in bad:
            a, b = differences(k)
            print(f"{k[0]} {k[1]} early {a:+d} fs, late {b:+d} fs")
        print("PASS" if passed else "FAIL", f"on the supplied intervals, {len(bad)} failing input/corner pairs.")
        print("Fixed guard-03 timing model. Host slew, loading, actual layout and qualification still required.")
    return passed


def sdc_times(text):
    """Read the common 4 ns constraint and all nine prior minima from the actual run."""
    lines = [line for line in text.splitlines() if line.startswith("set_input_delay ")]
    all_ports = " -clock $clocks $all_inputs_wo_clk_rst"
    require("set input_delay_value [expr $::env(CLOCK_PERIOD) * $::env(IO_DELAY_CONSTRAINT) / 100]" in text,
            "Unexpected input units")
    if lines == ["set_input_delay $input_delay_value" + all_ports]:
        return dict.fromkeys(slots.PORTS, 4000000)
    require(lines and lines[0] == "set_input_delay -max $input_delay_value" + all_ports, "Expected a common maximum")
    for earlier in ("0.0", "0.2"):
        if lines[1:] == ["set_input_delay -min " + earlier + all_ports]:
            return dict.fromkeys(slots.PORTS, tc.fs(earlier + "00000"))
    require(len(lines) == 20 and lines[1].startswith("set_input_delay -min 0.0 -clock $clocks [get_ports {ena "),
            "Unexpected projected launches")
    times = {}
    for line in lines[2:]:
        _, edge, _, value, _, _, _, _ = line.split()
        pin = line.split("{", 1)[1].split("}", 1)[0]
        key = pin, edge
        require(line == f"set_input_delay {edge} -min {value} -clock $clocks [get_ports {{{pin}}}]"
                and edge in ("-rise", "-fall") and pin in slots.PORTS and key not in times, "Changed input delay")
        times[key] = tc.fs(value)
    require(all(times[p, "-rise"] == times[p, "-fall"] for p in slots.PORTS), "Split reference arrival")
    return {p: times[p, "-rise"] for p in slots.PORTS}


def direct_table(work, host, review, pads, output, resistance):
    """Tie every new row to its timer input, logged endpoint and existing check."""
    measured = read_json(review / "report.json")
    file_record(review, "checks.json", measured["evidence"]["checks.json"])
    file_record(resistance, "checks.json", read_json(resistance / "report.json")["checks"])
    base, alt = (read_json(folder / "checks.json") for folder in (review, resistance))
    logs = {folder: read_json(folder / "report.json")["logs"] for folder in (host, output, pads)}
    plans = {}

    def source(d):
        if d.startswith("itf_"):
            return resistance / ("timing" if d == "itf_stock" else "interface")
        if d == "stock":
            return work / "timing"
        if d in stress.MACRO:
            return host
        return pads if d in stress.PROJECTED else output

    def task(folder, key):
        if folder not in plans:
            plan = read_json(folder / "inputs/plan.json")
            plans[folder] = {t["name"]: t for t in plan["tasks"]}, plan["inputs"]
        tasks, inputs = plans[folder]
        item = tasks[key]
        env = item["env"]
        path = env["_SDC_IN"]
        require(Path(path).parent == Path("/work") and env["CLOCK_PERIOD"] == "20.0"
                and env["IO_DELAY_CONSTRAINT"] == "20", "Changed input budget")
        file_record(folder / "inputs", Path(path).name, inputs[path])
        return item, (folder / "inputs" / Path(path).name).read_text()

    def common(item):
        return item["probe"], {k: v for k, v in item["env"].items() if k != "_SDC_IN"}

    def omit_delays(text):
        return [line for line in text.splitlines() if not line.startswith(("set_input_delay -rise -min ",
                                                                            "set_input_delay -fall -min "))]

    for split, collapsed in REPEATS.items():
        for corner in tc.CORNERS:
            before, a = task(pads, split + "-" + corner)
            after, b = task(pads, collapsed + "-" + corner)
            require(common(before) == common(after) and omit_delays(a) == omit_delays(b),
                    "Different circuits after replacing both polarities")

    lines = []
    for d, corner in CASES:
        key = d.removeprefix("itf_") + "-" + corner
        folder = source(d)
        _, sdc = task(folder, key)
        times = sdc_times(sdc)
        if folder in logs:
            sha = logs[folder][key]
        else:
            sha = (base if d == "stock" else alt)[key]["log_sha256"]
        file_record(folder / "results", key + ".log", sha)
        ports = ti.ports((folder / "results" / (key + ".log")).read_text())
        fields = [d, corner]
        for pin in slots.PORTS:
            end, h, _ = ports[pin]
            fields.extend([str(times[pin]), str(h), end])
        lines.append("\t".join(fields))
    return "\n".join(lines) + "\n"


def capture(out, trial, create):
    run = "guard-03"
    output, resistance = (tb.directory(prefix + "-" + run) for prefix in ("output", "itf"))
    review = tb.directory("guard-review-03")
    host, pads = (tb.directory(prefix + "-" + run) for prefix in ("host", "pads"))
    record = replay.guard_record(review, host, pads, output, resistance)
    work, original, projection = load.verified_inputs(output, resistance, trial)
    require((work.name, original, projection) == (run, host, pads), "Changed host or chip under test")
    text = direct_table(work, host, review, pads, output, resistance)
    data = model("guard", text)
    path = out / "arrivals.tsv"
    if create:
        with path.open("x") as stream:
            stream.write(text)
    require(path.read_text() == text, "Changed port arrival table")
    require(check(data, thresholds(data), True), "Thresholds should fit")
    report = dict(schema="pinwheel.timing-arrivals.v1", gds=record["gds"], replay=replay.PINS,
                  artifacts={"arrivals.tsv": digest(path)}, qualified_timing=False,
                  inputs=len(ORDER), holds=sum(len(h) for _, h in data[1].values()))
    if create:
        write(out / "report.json", report)
    require(read_json(out / "report.json") == report, "Changed absolute input replay")


def regress():
    data = benchmark("guard")
    edge = thresholds(data)
    require(check(data, edge, True), "Boundary vector rejected")
    for scope, offset, expected in (("row", 0, True), ("all", 0, False), ("all", 137, False),
                                    ("all", 138, True), ("all", 250, True)):
        rows = projected(scope, offset, 100)
        require(check(data, rows, False, False) == expected, "Different host projection result")
    low = dict(edge)
    pin = tc.PVT[0], "rst_n"
    a, b = low[pin]
    low[pin] = a - 1, b
    require(not check(data, low, False, False), "Missed a 1 fs early arrival")
    low[pin] = a, b + 1
    require(not check(data, low, False, False), "Missed a 1 fs late arrival")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--limits", action="store_true", help="Print the model's permitted input intervals in fs")
    source.add_argument("--arrivals", type=Path, help="Evaluate a TSV of the actual host's input timing guarantees")
    source.add_argument("--profile", choices=("selected", "row", "all"), help="Use borrowed arrivals")
    source.add_argument("--tag", help="Verify the local measurements and rebuild the direct timing table")
    parser.add_argument("--trial", type=Path)
    parser.add_argument("--recheck", action="store_true", help="Only verify an existing local table")
    parser.add_argument("--offset-ps", type=int)
    parser.add_argument("--jitter-ps", type=int)
    parser.add_argument("--emit", action="store_true", help="Print a borrowed profile as an example TSV")
    parser.add_argument("--fast", action="store_true", help="Run native checks without elaborating the kernel proof")
    parser.add_argument("--require-pass", action="store_true")
    args = parser.parse_args()
    if not args.profile and (args.emit or args.offset_ps is not None or args.jitter_ps is not None):
        parser.error("Only apply offsets or jitter to --profile. Supplied arrival bounds must include both.")
    if not args.tag and (args.trial or args.recheck):
        parser.error("--trial and --recheck apply only to --tag")
    if (args.limits or args.emit or args.tag) and (args.fast or args.require_pass):
        parser.error("Use --fast and --require-pass only to evaluate a timing profile")
    if args.tag:
        if not args.trial:
            parser.error("Use --trial for local replay")
        trial = args.trial.resolve(strict=True)
        capture(tb.directory(args.tag) if args.recheck else tc.fresh(args.tag), trial, not args.recheck)
        return
    if args.limits:
        print(render(thresholds(benchmark("guard"))), end="")
        return
    if args.profile:
        rows = projected(args.profile, args.offset_ps or 0, 100 if args.jitter_ps is None else args.jitter_ps)
        if args.emit:
            print(render(rows), end="")
            return
    else:
        rows = parse(args.arrivals.read_text())
    passed = check(benchmark("guard"), rows, not args.fast)
    if args.require_pass and not passed:
        raise SystemExit("The timing profile misses at least one condition")


if __name__ == "__main__":
    main()
