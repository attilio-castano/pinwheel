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


def margins(raw, split=False):
    """Subtract each target, then test adjusted hold and setup against zero."""
    cases = {}
    for key, values in raw.items():
        _, rc, pvt = key.split("-", 2)
        require(rc in tc.RC and values.keys() == TARGET.keys() | {"ena"}, "Unexpected case or pin set")
        index = tc.PVT.index(pvt)
        rows = {}
        for pin, target in TARGET.items():
            sink, h, s = values[pin]
            for name, _, estimates in options(pin, split):
                rows[pin + "/" + name] = sink, h + estimates[index] - target, s - estimates[3] - target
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


def screen(out, work, review, host, budget, projection, trial, *, create, reset_study=None):
    raw = measured(projection, work, review, host, budget, trial)
    split = reset_study is not None
    if split:
        tr.experiment(work, review, host, reset_study, trial, None)
        raw = register_cases(raw, read_json(projection / "report.json")["results"],
                             read_json(reset_study / "report.json")["results_fs"])
    cases = margins(raw, split)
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
    if split:
        refs["reset_study"] = dict(tag=reset_study.name, sha256=digest(reset_study / "report.json"))
        result.update(schema="pinwheel.timing-ingress.v2", reset_scope="register-only",
                      output_recheck_required=True, buffered_fs=list(BUFFERED))
    if create:
        write(out / "report.json", result)
        print(out, "extra", extra, "uncovered", missing)
    require(read_json(out / "report.json") == result, "Changed input proposal")
    return result


def verify(name, work, trial):
    folder = tp.tb.directory(name)
    report = read_json(folder / "report.json")
    refs = {k: tp.tb.directory(v["tag"]) for k, v in report["inputs"].items()}
    plan = screen(folder, work, trial=trial, **refs, create=False)
    require(plan["routable"], "Incomplete or empty input plan")
    return dict(tag=name, sha256=digest(folder / "report.json"), extra=plan["extra"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("attempt", "review", "interface", "budget", "projection", "tag"):
        parser.add_argument("--" + name, required=True)
    parser.add_argument("--trial", required=True, type=Path)
    parser.add_argument("--reset-study", help="Screen reset only to registers and defer outputs to the next pass")
    args = parser.parse_args()
    screen(tc.fresh(args.tag), tp.tb.directory(args.attempt), tp.tb.directory(args.review),
           tp.tb.directory(args.interface), tp.tb.directory(args.budget), tp.tb.directory(args.projection),
           args.trial.resolve(strict=True), create=True,
           reset_study=tp.tb.directory(args.reset_study) if args.reset_study else None)
