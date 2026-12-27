"""Screen additional input delays against measured pad-to-slot stress cases.

Hold gains and setup costs are routing hypotheses, in fs. Use the slow
corner for the cost ceiling and separate the gain by PVT. Screen every
candidate in every applicable case before choosing the shortest passing
chain. The new input stages must be placed, routed and measured again.
"""
import argparse
from collections import Counter
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_closure as tc
import timing_measure as tm
import timing_parent as tp
import timing_reset as tr

D3 = "dlygate4sd3_1"
D1 = "dlygate4sd1_1"
TEST = {"pass": (0, 0)}
# Fast, slow and typical gain and the setup cost. The short reset option
# assumes that both sites are near the existing buffer. It has much less
# setup room than the data paths. Keep these assumptions in the record.
DATA = (210000, 485000, 305000, 1200000)
RESET = (300000, 660000, 420000, 895000)
# Only available for register screening after checking the reset estimate.
# The typical gain is interpolated conservatively, not a third measurement.
BUFFERED = (270000, 650000, 390000, 800000)
TARGET = {"rst_n": 25000, **dict.fromkeys(tp.ORDER[2:], 50000)}


def options(pin, split=False):
    require(pin in TARGET, "Invalid input channel")
    yield "keep", [], (0, 0, 0, 0)
    for i in range(1, 2 if pin == "rst_n" else 4):
        yield f"long{i}", [D3] * i, tuple(i * x for x in DATA)
    if pin == "rst_n":
        if split:
            yield "buffered", [D3, "buf_1"], BUFFERED
        yield "mixed", [D3, D1], RESET


def margins(raw, split=False, early=0):
    """Charge earlier data and reset launches on hold only. Keep the 4 ns maximum."""
    require(type(early) is int and early >= 0, "Negative launch allowance")
    cases = {}
    for key, values in raw.items():
        _, rc, pvt = key.split("-", 2)
        require(rc in tc.RC and values.keys() == TARGET.keys() | {"ena"}, "Unexpected case or pin set")
        index = tc.PVT.index(pvt)
        rows = {}
        for pin, target in TARGET.items():
            sink, h, s = values[pin]
            for name, _, estimates in options(pin, split):
                rows[pin + "/" + name] = sink, h + estimates[index] - target - early, s - estimates[3] - target
        cases[key] = rows
    return cases


def choose(selections, split=False):
    extra, missing = {}, []
    for pin in TARGET:
        for name, chain, _ in options(pin, split):
            if selections[pin + "/" + name] == "pass":
                if chain:
                    extra[pin] = chain
                break
        else:
            missing.append(pin)
    return extra, missing


def measured(folder, work, review, host, budget, trial):
    report, _ = tp.experiment(work, review, host, budget, trial, None, None, folder, None)
    require(report["schema"] == "pinwheel.pad-projection.v2", "Need unshifted measurements with both drivers")
    raw = {}
    # Use both the directional and collapsed observations, with each
    # polarity timed directly. Never infer a measurement from a phase.
    for group in ("stress", "split", "muxstress", "mux"):
        for corner in tc.CORNERS:
            key = group + "-" + corner
            raw[key] = tp.ti.ports((folder / "results" / (key + ".log")).read_text())
    return raw


def register_cases(raw, results, estimates):
    fast, slow = (estimates["3b"][key] for key in tr.CORNERS)
    require(fast["gain"] >= BUFFERED[0] and slow["gain"] >= BUFFERED[1]
            and max(fast["cost"], slow["cost"]) <= BUFFERED[3], "Reset estimate outside the sizing assumptions")
    filtered = {}
    for key, row in raw.items():
        group, corner = key.split("-", 1)
        cones = results[group]["reset_classes"][corner]
        dest, hold, setup = cones["register"]
        require(dest.endswith("/D") and not cones["port"][0].endswith("/D") and
                all(abs(min(v[i] for v in cones.values()) - row["rst_n"][i]) <= 5 for i in (1, 2)),
                "Different reset cone or launch")
        filtered[key] = dict(row, rst_n=(dest, hold, setup))
    return filtered


LEAVES = tc.LOCAL


def leaf_case(points, reset, data_room, index, early=0):
    """Use reset hold and the tighter of all three setup budgets at each D.

    Charging the entire input-channel cost even for destinations it never
    reaches is conservative. Use every other launch's unmodified setup
    before charging the new leaf cost on all paths.
    """
    result = {}
    for p, h in reset["min"].items():
        if not p.endswith("/D"):
            continue
        start, observed, setup = points[p]
        hold = h + BUFFERED[index] - early
        # A mux-driven clock also changes internal paths. Preserve a
        # tighter observed hold on launches outside the input repair.
        if start in tp.ORDER[1:] or hold <= observed:
            start = "rst_n"
        else:
            hold = observed
        result[p] = start, hold, min(setup, reset["max"][p] - BUFFERED[3], data_room)
    return result


def leaf_screen(folder, raw, extra, projection, create, early, long_leaf):
    options = LEAVES | tm.LONG_LEAF if long_leaf else LEAVES
    cases = {}
    for key, values in raw.items():
        index = tc.PVT.index(key.split("-", 2)[2])
        text = (projection / "results" / (key + ".log")).read_text()
        points = tc.read_case(text)
        reset = tp.reset_paths(text, points)
        room = min(values[p][2] - len(extra.get(p, [])) * DATA[3] for p in tp.ORDER[2:])
        cases[key] = leaf_case(points, reset, room, index, early)
    pins = next(iter(cases.values())).keys()
    require(len(pins) == 6037 and all(row.keys() == pins for row in cases.values()), "Changed D inventory")
    guard = TARGET["rst_n"]
    if create:
        folder.mkdir()
        tc.screen(folder, cases, guard, options, ("stress", "split", "muxstress", "mux"))
    record = read_json(folder / "screen.json")
    for name, key in (("windows.tsv", "output"), ("matrix.tsv", "input"), ("options.tsv", "options")):
        file_record(folder, name, record[key + "_sha256"])
    choices = tc.verify_choices((folder / "windows.tsv").read_text(), cases, options, guard)
    require(record["guard_fs"] == guard and record["matrix_sha256"] == tc.matrix_hash(cases)
            and record["assumptions_fs"] == {k: list(v) for k, v in options.items()}
            and record["counts"] == dict(Counter(choices.values())), "Changed D choices")
    return {k: v for k, v in choices.items() if v != "keep"}


def screen(out, work, review, host, budget, projection, trial, *, create, reset_study=None, local=False,
           early=0, long_leaf=False):
    require(not long_leaf or local, "The priority D3 requires register screening")
    raw = measured(projection, work, review, host, budget, trial)
    split = reset_study is not None
    if split:
        tr.experiment(work, review, host, reset_study, trial, None)
        raw = register_cases(raw, read_json(projection / "report.json")["results"],
                             read_json(reset_study / "report.json")["results_fs"])
    cases = margins(raw, split, early)
    if create:
        tc.screen(out, cases, 0, TEST, ("stress", "split", "muxstress", "mux"))
    record = read_json(out / "screen.json")
    for name, key in (("windows.tsv", "output"), ("matrix.tsv", "input"), ("options.tsv", "options")):
        file_record(out, name, record[key + "_sha256"])
    selected = tc.verify_choices((out / "windows.tsv").read_text(), cases, TEST, 0)
    require(record["guard_fs"] == 0 and record["matrix_sha256"] == tc.matrix_hash(cases)
            and record["assumptions_fs"] == {"pass": [0, 0]}
            and record["counts"] == dict(Counter(selected.values())), "Different input projection screen")
    extra, missing = choose(selected, split)
    refs = {k: dict(tag=p.name, sha256=digest(p / "report.json")) for k, p in
            (("review", review), ("host", host), ("budget", budget), ("projection", projection))}
    result = dict(schema="pinwheel.timing-ingress.v1", attempt=work.name, inputs=refs, cases=len(raw),
                  measured=tc.matrix_hash(raw), targets_fs=TARGET, pvt_order=list(tc.PVT), data_fs=list(DATA),
                  reset_fs=list(RESET), screen=digest(out / "screen.json"), qualified_timing=False,
                  extra=extra, missing=missing, routable=bool(extra and not missing))
    if early:
        result["early_fs"] = early
    if long_leaf:
        result["long_leaf_fs"] = {k: list(v) for k, v in tm.LONG_LEAF.items()}
    if split:
        refs["reset_study"] = dict(tag=reset_study.name, sha256=digest(reset_study / "report.json"))
        result.update(schema="pinwheel.timing-ingress.v2", reset_scope="register-only",
                      output_recheck_required=True, buffered_fs=list(BUFFERED))
    if local:
        require(split and missing == ["rst_n"], "Expected only the reset bottleneck")
        leaves = leaf_screen(out / "leaves", raw, extra, projection, create, early, long_leaf)
        missing = sorted(p for p, kind in leaves.items() if kind == "none")
        require(leaves and not leaves.keys() & {tc.CRC, tc.REQUEST}, "No leaves or a protected link")
        extra["rst_n"] = [D3, "buf_1"]
        result.update(leaves=leaves, missing=missing, routable=not missing,
                      leaf_screen=digest(out / "leaves/screen.json"))
        print("Reset leaf choices", dict(Counter(leaves.values())))
    if create:
        write(out / "report.json", result)
        print(out, "extra", extra, "uncovered", missing)
    require(read_json(out / "report.json") == result, "Changed input proposal")
    return result


def verify(name, work, trial):
    folder = tp.tb.directory(name)
    report = read_json(folder / "report.json")
    refs = {k: tp.tb.directory(v["tag"]) for k, v in report["inputs"].items()}
    plan = screen(folder, work, trial=trial, **refs, create=False, local="leaf_screen" in report,
                  early=report.get("early_fs", 0), long_leaf="long_leaf_fs" in report)
    require(plan["routable"], "Incomplete or empty input plan")
    return dict(tag=name, sha256=digest(folder / "report.json"), extra=plan["extra"], leaves=plan.get("leaves", {}))


def residuals(old, new, before, after, pvt, repair):
    """Signed fs above each predicted lower bound, positive for extra room."""
    index = tc.PVT.index(pvt)
    a, b = tc.read_case(old), tc.read_case(new)
    src, dst = tp.reset_paths(old, a), tp.reset_paths(new, b)
    require(src["min"].keys() == dst["min"].keys(), "Changed reset reachability")
    extra, leaves = repair["extra"], repair["leaves"]
    room = min(before[p][2] - len(extra.get(p, [])) * DATA[3] for p in tp.ORDER[2:])
    for p, (_, _, lower) in leaf_case(a, src, room, index).items():
        gain, cost = (LEAVES | tm.LONG_LEAF)[leaves.get(p, "keep")]
        yield "edited_setup" if p in leaves else "other_setup", p, b[p][2] - (lower - cost)
        yield "reset_hold", p, dst["min"][p] - (src["min"][p] + BUFFERED[index] + gain)
        yield "reset_setup", p, dst["max"][p] - (src["max"][p] - BUFFERED[3] - cost)
    for p in tp.ORDER[2:]:
        count = len(extra.get(p, []))
        yield "input_hold", p, after[p][1] - (before[p][1] + count * DATA[index])
        yield "input_setup", p, after[p][2] - (before[p][2] - count * DATA[3])


def summarize(rows):
    totals, misses, pins, worst = Counter(), Counter(), {}, {}
    for case, group, pin, delta in rows:
        totals[group] += 1
        value = delta, case, pin
        worst[group] = min(value, worst.get(group, value))
        if delta < 0:
            misses[group] += 1
            pins.setdefault(group, set()).add(pin)
    return {k: dict(checks=n, misses=misses[k], pins=len(pins.get(k, set())), worst=list(worst[k]))
            for k, n in totals.items()}


def feedback(out, work, review, host, budget, projection, trial, name):
    request = read_json(work / "request.json")
    parent = tp.tb.directory(request["parent"])
    repair = verify(name, parent, trial)
    require(request["extend"] == repair and repair["leaves"], "Match the register and input pass")
    source = read_json(tp.tb.directory(name) / "report.json")["inputs"]["projection"]
    old = tp.tb.directory(source["tag"])
    current = measured(projection, work, review, host, budget, trial)

    def observations():
        for key, after in current.items():
            a, b = [(d / "results" / (key + ".log")).read_text() for d in (old, projection)]
            for row in residuals(a, b, tp.ti.ports(a), after, key.split("-", 2)[2], repair):
                yield key, *row

    report = summarize(observations())
    write(out / "report.json", dict(schema="pinwheel.ingress-feedback.v1", attempt=work.name, prior=source,
                                    repair=repair, measured=digest(projection / "report.json"),
                                    residuals_fs=report, qualified_timing=False))
    for k, v in report.items():
        print(k, v)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("attempt", "review", "interface", "budget", "projection", "tag"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--trial", required=True, type=Path)
    parser.add_argument("--reset-study", help="Screen reset only to registers and defer outputs to the next pass")
    parser.add_argument("--reset-leaves", action="store_true", help="Try delays at individual D inputs as well")
    parser.add_argument("--host-early-ps", type=int, default=0, help="Extra early launch of data and reset in ps")
    parser.add_argument("--long-leaf", action="store_true", help="Also try a priority D3 on an individual D")
    parser.add_argument("--feedback", help="Compare the measured derivative to this earlier input screen")
    args = parser.parse_args()
    paths = [tp.tb.directory(k) for k in (args.attempt, args.review, args.interface, args.budget, args.projection)]
    trial = args.trial.resolve(strict=True)
    if args.feedback:
        require(not (args.reset_leaves or args.reset_study or args.host_early_ps or args.long_leaf),
                "Separate evaluation from sizing")
        feedback(tc.fresh(args.tag), *paths, trial, args.feedback)
    else:
        screen(tc.fresh(args.tag), *paths, trial, create=True, local=args.reset_leaves,
               early=args.host_early_ps * 1000, long_leaf=args.long_leaf,
               reset_study=tp.tb.directory(args.reset_study) if args.reset_study else None)
