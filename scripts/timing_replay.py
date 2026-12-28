"""Recheck a named 8×4 layout against its tracked timing benchmarks.

With just --chip, evaluate the loaded timer profiles in portable form.
With --entry and --readiness, replay the retained physical evidence, all
host challenge cases and the mixed timing graphs. This requires the
original local artifacts. No rerouting, Docker, network or publication.
"""
import argparse
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_contract as gate
import timing_crossing as crossing
import timing_derate as derate
import timing_derate_proof as rate
import timing_graph as tg
import timing_launch as launch
import timing_limit as limit
import timing_load as load
import timing_networks as networks
import timing_peer as peer
import timing_ports as ports
import timing_region as region
import timing_select as select
import timing_slots as slots
import timing_stress as stress

# Keep the specific GDS and launch replay together. A new streamout has
# to earn its own checks even when only the GDS datestamps differ.
RUNS = {
    "guard": ("guard-03", "contract-guard-03", "2a490f4a76476430fac18d8b6589bf18379849eb423703e6b593fad4226bda27"),
    "skew": ("skew-02", "contract-details-skew-02", "0b71b3955a6d8c2ad153f4ef4c6cd06fb67f2137d6938e7f8e0a0d60c9132c85"),
}
PINS = "39db43bd20ede9fb04b8cb60da18c0c1138687a353adb624e12cb1f3f4c0a373"


def guard_record(*folders):
    """Pin the exact layout, its 40-input replay and each additional input receipt used here."""
    run, _, gds = RUNS["guard"]
    replay = tb.directory("replay-pins-" + run)
    file_record(replay, "report.json", PINS)
    record = read_json(replay / "report.json")
    require(record["attempt"] == run and record["gds"] == gds, "Different guarded layout")
    file_record(tb.directory("views-" + run), "design.gds", gds)
    for folder in folders:
        require(folder == tb.directory(folder.name), "Need local measurement folders")
        file_record(folder, "report.json", record["inputs"][folder.name])
    return record


def measured(samples, loaded, rate):
    """Isolate one measured derate before adding the mixed constraints."""
    chip = {}
    channels = {k: (0, []) for k in samples[slots.SELECTED]}
    for (n, profile, corner), (h, s, holds) in loaded.items():
        if rate != n:
            continue
        chip[profile, corner] = (h + 250000)*tg.FS, (s - 19750000)*tg.FS
        pvt = corner.split("-", 1)[1]
        for pin, hold in holds.items():
            k = pvt, pin
            reference = samples[slots.SELECTED][k][0]
            channels[k][1].append((hold + 250000 - reference)*tg.FS)
    require(rate in (5, 6) and len(chip) == 72 and all(len(v) == 24 for _, v in channels.values()),
            "Incomplete timer observations")
    return chip, channels, []


def windows(name, prove):
    table = gate.benchmark(name)[0]
    samples = slots.benchmark()
    results = {}
    for pct in (5, 6):
        data = measured(samples, table, pct)
        for area in ("row", "all"):
            bounds = gate.envelope(samples, area == "row", data, prove)
            h, cycle, low, high = bounds
            values = h - 250*tb.PS, 19750*tb.PS - cycle, low + 350*tb.PS, high - 100*tb.PS
            require(all(v % tg.FS == 0 for v in values), "Expected whole fs in timer limits")
            results[pct, area] = tuple(v // tg.FS for v in values)
    return results


def describe(bounds):
    print("Loaded measurements, ±100 ps, no extra reserve. Timing and nominal offset in ps.")
    for (pct, area), (h, s, low, high) in sorted(bounds.items()):
        print(f"{pct}% {area:3} hold {h/1000:+.3f}  setup {s/1000:+.3f}  "
              f"offset [{low/1000:+.3f}, {high/1000:+.3f}]")


def challenges(bounds):
    """Test the row and all-location budgets and straddle the 5% early limit."""
    low = bounds[5, "all"][2]
    first_ps = -(-low // 1000)
    expect = {}
    for n in (5, 6):
        for area, d in (("row", 0), ("all", 250)):
            expect[n, area, d] = 25000 if n == 5 else 0
    require(1 < first_ps < 250, "Need an interior positive crossing")
    for d in (0, first_ps - 1, first_ps):
        expect[5, "all", d] = 0
    return expect


def confirm(bounds, key, guard, result):
    n, area, d = key
    h, s, low, high = bounds[n, area]
    expected = min(h, 1000*d - low)
    negative = n == 5 and area == "all" and 1000*d < low
    require(result["cases"] == 72 and result["endpoints"] == 6051 and s >= guard and 1000*d <= high,
            "Invalid comparison or late timing failure")
    require(abs(result["hold_fs"] - expected) <= 5 and abs(result["setup_fs"] - s) <= 5,
            "Timer disagrees with launch projection")
    require(result["setup_fs"] >= guard and result["failing_setup_endpoints"] == 0
            and (expected < 0) == (result["hold_fs"] < 0) == (result["failing_hold_endpoints"] > 0) == negative
            and (negative or min(result["hold_fs"], expected) >= guard), "Wrong sign or reserve")
    return dict(predicted_fs=expected, hold_fs=result["hold_fs"], setup_fs=result["setup_fs"],
                missed_hold=result["failing_hold_endpoints"], required_fs=guard, negative_control=negative)


def selection(name, logic, entry, folder):
    file_record(entry / "behavior", "exact-succession.bin", select.TRACE)

    def trace(file):
        return list(select.behavior.EDGE.iter_unpack(file.read_bytes()))

    original = trace(entry / "behavior/exact-succession.bin")
    record = read_json(folder / "report.json")
    require(record["schema"] == "pinwheel.select-replay.v1" and record["attempt"] == name
            and record["logic"] == digest(logic / "report.json") and record["original"] == select.TRACE
            and record["qualified_timing"] is False, "Wrong select replay")
    for file in ("rtl.bin", "gate.bin"):
        file_record(folder, file, record["result"]["sha256"])
        require(select.compare(original, trace(folder / file)) == record["result"]["summary"],
                "Changed select trace")
    return record["result"]["summary"]["lead_cycles"]


def shifted(work, folders, host, resistance, trial, assets, bounds):
    output = folders["output"]
    projection = read_json(folders["pads"] / "prediction.json")["forecasts"]["stress"]["ports"]
    # stress.certify has already checked the 5% simple shift. Repeat
    # the 6% simple shift before moving the individual port arrivals.
    six = load.challenge(work, host, output, resistance, assets, trial, folders["advance6"], None,
                         folders["loaded6"], 100000, rate=6)
    require(six["cases"] == 72 and min(six["hold_fs"], six["setup_fs"]) >= 0, "6% input advance failed")
    results = {}
    for key, guard in challenges(bounds).items():
        n, area, d = key
        profile = load.slot_profile(projection, area, 100000, 1000*d)
        base = folders["load" if n == 5 else "loaded6"]
        label = f"slots{n}-{area}-{d}"
        observation = load.challenge(work, host, output, resistance, assets, trial, folders[label], None,
                                     base, 100000, rate=n, profile=profile)
        results[label] = confirm(bounds, key, guard, observation)
        print(label, results[label], flush=True)
    return results


def pin_cases(name):
    """Predict the measured part of four tests of the mixed and loaded plan."""
    require(name == "guard", "The independent input experiments use guard-03")
    samples = slots.benchmark()
    obs = gate.benchmark(name)
    chip, channels, controls = gate.inputs(samples, *obs)
    arrivals = ports.spread(samples, False)
    windows = ports.windows(ports.grouped(arrivals, channels, controls), 100)
    plan = ports.earliest(windows)
    require(plan and min(min(h - 250*tb.PS, s + 19750*tb.PS) for h, s in chip.values()) >= 0,
            "No joint plan for independent launches")
    tests = {}
    for pct, kind in ((5, "split"), (6, "split"), (5, "rst"), (5, "trim")):
        moves = plan
        if kind == "rst":
            moves = {p: d if p == "rst_n" else 0 for p, d in plan.items()}
        if kind == "trim":
            moves = {p: max(0, d - 1) for p, d in plan.items()}
        loaded = [(k, v) for k, v in obs[0].items() if k[0] == pct]
        results = []
        for (_, _, corner), (_, _, holds) in loaded:
            pvt = corner.split("-", 1)[1]
            for pin in slots.PORTS:
                base = samples[slots.SELECTED][pvt, pin][0]
                delta = arrivals[pvt, pin][0] - base + (moves[pin] - 100)*1000
                results.append((holds[pin] + delta, pin))
        hold, winner = min(results)
        setup = min(s for _, (_, s, _) in loaded)
        guard = 25000 if pct == 5 else 0
        # The limiting inputs beat the aligned winner on these layouts.
        require(len(loaded) == 72 and hold < min(h for _, (h, _, _) in loaded)
                and setup >= guard and (hold >= guard) == (kind == "split")
                and (hold < 0) == (kind == "rst"), "Changed measured control")
        tests[f"pins{pct}-{kind}"] = dict(rate=pct, offsets_ps=moves, winner=winner,
                                          predicted_fs=hold, setup_fs=setup, required_fs=guard)
    return tests


def pin_result(case, result):
    h, g = result["hold_fs"], case["required_fs"]
    target = case["predicted_fs"]
    require(result["cases"] == 72 and result["endpoints"] == 6051 and result["failing_setup_endpoints"] == 0
            and abs(result["setup_fs"] - case["setup_fs"]) <= 5 and result["setup_fs"] >= g
            and abs(h - target) <= 5 and (target < 0) == (h < 0) == (result["failing_hold_endpoints"] > 0)
            and (target >= g) == (h >= g), "Individual input response missed the prediction")
    return case | dict(hold_fs=h, setup_fs=result["setup_fs"], missed_hold=result["failing_hold_endpoints"],
                       negative_control=target < g)


def check_pins(work, folders, host, trial, assets, tests):
    projection = read_json(folders["pads"] / "prediction.json")["forecasts"]["stress"]["ports"]
    results = {}
    for label, case in tests.items():
        n = case["rate"]
        base = folders["load" if n == 5 else "loaded6"]
        offsets = {p: ps*1000 for p, ps in case["offsets_ps"].items()}
        profile = load.slot_profile(projection, "all", 100000, offsets)
        observation = load.challenge(work, host, folders["output"], folders["resistance"], assets, trial,
                                     folders[label], None, base, 100000, rate=n, profile=profile)
        results[label] = pin_result(case, observation)
        logs = read_json(folders[label] / "report.json")["logs"]
        h, winner, end = min((slack, src, pin) for key in logs
                             for pin, (src, slack, _) in tc.read_case(
                                 (folders[label] / "results" / (key + ".log")).read_text()).items())
        require((h, winner) == (observation["hold_fs"], case["winner"]), "The controlling input changed")
        results[label]["capture"] = end
        print(label, results[label], flush=True)
    return results


def sources(name, bounds):
    run, contract, gds = RUNS[name]
    names = ["score", "pads", "output", "stress", "load", "early", "loaded6", "advance6", "networks", "crossing",
             "select", "limit", "dcheck", "rate", "launch-proof"]
    names.extend(f"slots{n}-{area}-{d}" for n, area, d in challenges(bounds))
    folders = {label: tb.directory(label + "-" + run) for label in names}
    folders["contract"] = tb.directory(contract)
    assessment = read_json(folders["score"] / "report.json")
    require(assessment["attempt"] == run and assessment["local_checks_passed"] and assessment["measured_guard_met"]
            and assessment["guard_fs"] == 25000 and assessment["checks"]["views"]["gds"] == gds,
            "Expected a complete 25 ps local assessment on the selected streamout")
    for key, ref in assessment["evidence"].items():
        require(key not in folders, "Duplicate evidence key")
        folders[key] = tb.directory(ref["tag"])
        file_record(folders[key], "report.json", ref["sha256"])
    file_record(folders["views"], "design.gds", gds)
    return folders


def check_tables(name, folders):
    """Check the link from the reviewed GDS down to the portable measurements."""
    for label, path, expected in (
        ("contract", "contract.tsv", gate.BENCHMARKS[name]), ("contract", "paths.tsv", gate.PATHS[name]),
        ("stress", "stress.tsv", stress.BENCHMARKS[name]), ("stress", "pins.tsv", cap.BENCHMARKS[name]),
        ("networks", "limits.tsv", networks.BENCHMARKS[name]), ("crossing", "limits.tsv", crossing.BENCHMARKS[name]),
        ("budget", "classes.tsv", tb.BENCHMARKS[name]), ("launch-proof", "launch.tsv", launch.BENCHMARKS[name]),
    ):
        file_record(folders[label], path, expected)
    require(peer.extract(folders["budget"]) == peer.benchmark(name), "Different peer table")


def verify(name, bounds, entry, readiness, tests):
    run, _, gds = RUNS[name]
    work = tb.directory(run)
    folders = sources(name, bounds)
    for label in tests:
        folders[label] = tb.directory(label + "-" + run)
    assets, trial = readiness / "parent-run-98", readiness / "inputs/frozen-evidence/8x4-hold-cap-20261107/trial-02"
    timing = entry / "current/timing"

    def receipts():
        return {folder.name: digest(folder / "report.json") for folder in folders.values()}

    hashes = receipts()
    check_tables(name, folders)
    sampled = slots.extract(assets, readiness / "selector-05")
    require(slots.parse(sampled) == slots.benchmark(), "Wrong host launch profiles")
    lead = selection(run, folders["logic"], entry, folders["select"])
    review, host, budget = (folders[k] for k in ("review", "interface", "budget"))
    print("Checking uncertainty and coherent derates", flush=True)
    limit.evidence(work, review, host, budget, trial, folders["limit"])
    forecast = tb.directory("derate-" + run)
    origin = read_json(forecast / "forecast.json")
    for key in ("graph", "budget"):
        file_record(folders[key], "report.json", origin[key])
    rate.prove(forecast, folders["rate"], False)
    derate.measure(folders["dcheck"], work, review, host, forecast, trial, None)
    print("Reopening the assessment, clock, logic and measured inputs", flush=True)
    launch.certify(folders["launch-proof"], work, review, host, budget, folders["pads"], trial, create=False)
    stress.certify(folders["score"], folders["pads"], folders["output"], timing, trial, folders["stress"],
                   False, folders["load"], assets, folders["early"])
    gate.capture(run, name, folders["contract"], trial, assets, False)
    loads = shifted(work, folders, host, folders["resistance"], trial, assets, bounds)
    if tests:
        loads.update(check_pins(work, folders, host, trial, assets, tests))
    print("Replaying the mixed graphs and fractional crossings", flush=True)
    hits = crossing.extract(folders["networks"], trial, folders["crossing"], False)
    require(hits == crossing.benchmark(name, fast=True), "Different portable derate limits")
    aligned = gate.compare(name, details=True)
    later = gate.compare(name, offset=250, details=True)
    require(aligned == {"row": True, "all": False} and all(later.values()), "Unexpected host contract")
    check_tables(name, folders)
    require(hashes == receipts(), "Input receipt changed during replay")
    return dict(schema="pinwheel.timing-replay.v1", attempt=run, gds=gds, inputs=hashes,
                selector_lead_cycles=lead, loaded_checks=loads, mixed_crossings=hits,
                loaded_limits_fs={f"{n}-{area}": list(pair) for (n, area), pair in bounds.items()},
                aligned=aligned, plus_250_ps=later, qualified_timing=False, tapeout_ready=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--chip", choices=RUNS, required=True)
    parser.add_argument("--per-pin", action="store_true", help="Add guard-03 input tests and two negative controls")
    parser.add_argument("--entry", type=Path, help="Local submission rehearsal with timing and behavior inputs")
    parser.add_argument("--readiness", type=Path, help="December 26 input directory including parent-run-98")
    parser.add_argument("--tag", help="Local replay receipt under build/lean-timing")
    parser.add_argument("--recheck", action="store_true")
    parser.add_argument("--fast", action="store_true", help="Omit kernel proofs on the portable measured windows")
    args = parser.parse_args()
    files = args.entry, args.readiness, args.tag
    if any(files) or args.recheck:
        require(all(files) and not args.fast, "Use --entry, --readiness and --tag together for a full local replay")
    bounds = windows(args.chip, not args.fast)
    describe(bounds)
    tests = pin_cases(args.chip) if args.per_pin else {}
    if tests:
        require(ports.check(args.chip, False, prove=not args.fast), "Independent launch proof failed")
        for label, case in tests.items():
            print(label, case["winner"], f"predicted hold {case['predicted_fs']/1000:+.3f} ps, "
                  f"reserve {case['required_fs']/1000} ps")
    if args.tag:
        out = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        report = verify(args.chip, bounds, args.entry.resolve(strict=True), args.readiness.resolve(strict=True), tests)
        if not args.recheck:
            write(out / "report.json", report)
        require(read_json(out / "report.json") == report, "Timing replay changed")
        print("Verified local GDS", report["gds"], out)
    print("Engineering measurements only. Final placement, power, extraction and qualification remain open.")


if __name__ == "__main__":
    main()
