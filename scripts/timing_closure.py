"""Screen the frozen 8×4 chip in Lean, preserving all setup and hold checks.

Input is the current/timing directory of the local submission rehearsal.
The table of effects is a hypothesis to test after routing. No candidate
modifies the baseline, timing exceptions or release assets.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import re
import subprocess
import time

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
from submission_precheck import CURRENT, ROOT, release
import submission_extract as extraction

BASE = ROOT / "build/lean-timing"
SCENARIOS = ("frozen", "stock")
RC = ("MIN", "TYP", "MAX")
PVT = ("nom_fast_1p32V_m40C", "nom_slow_1p08V_125C", "nom_typ_1p20V_25C")
CORNERS = tuple(f"{rc}-{pvt}" for rc in RC for pvt in PVT)
ENDPOINTS = "a300bcc27c7994176335c70536b3b245508f29662aba4cca35e55a09814fb5ca"
# Digest over normalized case/endpoint/launch/hold/setup rows, independent of
# machine paths, SPEF creation dates and unrelated tool messages.
FROZEN_MATRIX = "de20a2af22ddfdca795b22d5ce61b055e774edbd5351c1d195b3602cdcab891f"
CRC = "engine.frontend._1439_/D"
REQUEST = "engine.frontend._0246_/D"
# Screening assumptions only. Each pair is (minimum net hold gain, maximum
# net setup cost) in fs and includes an allowance for replacing a D pin load.
# Never infer these net changes solely from a Liberty delay arc.
OPTIONS = {"keep": (0, 0), "buf_1": (20000, 500000),
           "dlygate4sd1_1": (60000, 650000), "dlygate4sd2_1": (90000, 800000)}
# The first 4,950-cell experiment motivates a second hypothesis. Price
# ordinary buffering more conservatively. Reserve a nearby site when
# only a very short branch fits. Recheck *all* effects after routing.
LOCAL = {"keep": (0, 0), "buf_1": (27000, 1300000), "buf_close": (27000, 500000),
         "dlygate4sd1_1": (80000, 1500000), "dlygate4sd2_1": (90000, 1700000)}
CATALOGUES = {"pilot": OPTIONS, "local": LOCAL}


def fresh(tag):
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_-]*", tag) and BASE.resolve() == BASE,
            "Use a fresh local tag under build/lean-timing")
    out = BASE / tag
    out.mkdir(parents=True, exist_ok=False)
    return out


def fs(ns):
    """Parse the tool's six decimal ns display, without a binary float round trip."""
    require(re.fullmatch(r"-?\d+\.\d{6}", ns), f"Expected six-decimal ns, got {ns!r}")
    return int(ns.replace(".", ""))


def read_case(text):
    """Worst hold and worst setup for each constrained endpoint, plus the hold launch."""
    data = {"min": {}, "max": {}, "start": {}}
    for line in text.splitlines():
        if line.startswith("PINWHEEL_COVERAGE_PATH\t"):
            _, mode, end, value = line.split("\t")
            require(mode in ("min", "max"), "Unknown timing mode")
            value = fs(value)
        elif line.startswith("PINWHEEL_HOLD_START\t"):
            _, end, value = line.split("\t")
            mode = "start"
        else:
            continue
        require(end not in data[mode] and end and value != "", f"Missing or duplicate {mode} row")
        data[mode][end] = value
    pins = sorted(data["min"])
    require(data["min"].keys() == data["max"].keys() == data["start"].keys()
            and hashlib.sha256(("\n".join(pins) + "\n").encode()).hexdigest() == ENDPOINTS,
            "Missing or substituted endpoint")
    return {pin: (data["start"][pin], data["min"][pin], data["max"][pin]) for pin in pins}


def matrix_hash(matrix):
    h = hashlib.sha256()
    for key in sorted(matrix):
        for pin, (start, hold, setup) in sorted(matrix[key].items()):
            h.update(f"{key}\t{pin}\t{start}\t{hold}\t{setup}\n".encode())
    return h.hexdigest()


def baseline(timing):
    receipt = read_json(timing / "readback.json")
    require(receipt["schema"] == "pinwheel.current-ttihp27a-timing.v1"
            and receipt["target_gds_sha256"] == release.GDS and receipt["pdk"] == CURRENT.pdk
            and receipt["image"] == extraction.STOCK.image and receipt["sta_sha256"] == extraction.STA
            and receipt["qualified_timing"] is False and set(receipt["scenarios"]) == set(SCENARIOS),
            "Unexpected STA or frozen chip")
    matrix = {}
    for scenario in SCENARIOS:
        rows = receipt["scenarios"][scenario]["cases"]
        require(sorted(r["corner"] for r in rows) == sorted(CORNERS), "Lost or repeated corner")
        for r in rows:
            key = scenario + "-" + r["corner"]
            file_record(timing / "results", key + ".log", r["log_sha256"])
            matrix[key] = read_case((timing / "results" / (key + ".log")).read_text())
    actual = matrix_hash(matrix)
    require(actual == FROZEN_MATRIX, f"Review changed normalized chip data: {actual}")
    return matrix


def summarize(cases):
    pairs = {}
    for rows in cases.values():
        for pin, (start, hold, _) in rows.items():
            if hold < 0:
                pairs[start, pin] = min(hold, pairs.get((start, pin), 0))
    feedback = {p: h for (q, p), h in pairs.items() if p.endswith("/D") and q == p[:-1] + "Q"}
    worst = min(feedback, key=feedback.get) if feedback else None
    return dict(cases=len(cases), endpoints=len(next(iter(cases.values()))),
                hold_fs=min(h for x in cases.values() for _, h, _ in x.values()),
                setup_fs=min(s for x in cases.values() for _, _, s in x.values()),
                failing_hold_endpoints=len({p for _, p in pairs}),
                failing_setup_endpoints=len({p for x in cases.values() for p, (_, _, s) in x.items() if s < 0}),
                failing_worst_pairs=len(pairs), failing_feedback_pairs=len(feedback),
                worst_feedback=None if worst is None else dict(pin=worst, hold_fs=feedback[worst]))


def margins(matrix, pin, guard):
    return (guard - min(rows[pin][1] for rows in matrix.values()),
            min(rows[pin][2] for rows in matrix.values()) - guard)


def verify_choices(text, matrix, options, guard):
    """Independent integer arithmetic and first-fit policy for every Lean output row."""
    cells = {}
    for line in text.splitlines():
        pin, need, room, choice = line.split("\t")
        require(pin not in cells, "Duplicate selection")
        required, available = margins(matrix, pin, guard)
        first = next((c for c, (lo, hi) in options.items() if required <= lo and hi <= available), "none")
        require((int(need), int(room), choice) == (required, available, first),
                f"Lean and report arithmetic disagree at {pin}")
        cells[pin] = choice
    require(cells.keys() == next(iter(matrix.values())).keys(), "Lost endpoint in screen")
    return cells


def screen(out, matrix, guard, options=OPTIONS, scenarios=SCENARIOS):
    require(guard >= 0, "Negative guard")
    keys = sorted(matrix)
    table, cells = out / "matrix.tsv", out / "options.tsv"
    with table.open("x") as stream:
        print("endpoint", *keys, sep="\t", file=stream)
        for p in sorted(matrix[keys[0]]):
            print(p, *(f"{matrix[k][p][1]},{matrix[k][p][2]}" for k in keys), sep="\t", file=stream)
    cells.write_text("".join(f"{name}\t{a}\t{b}\n" for name, (a, b) in options.items()))
    subprocess.run(["lake", "build", "timing_screen"], cwd=ROOT, check=True, timeout=300)
    exe = ROOT / ".lake/build/bin/timing_screen"
    start = time.monotonic()
    result = subprocess.run([exe, table, cells, str(guard)], check=True, capture_output=True, text=True, timeout=60)
    elapsed = time.monotonic() - start
    path = out / "windows.tsv"
    path.write_text(result.stdout)
    selected = verify_choices(result.stdout, matrix, options, guard)
    report = dict(schema="pinwheel.timing-screen.v1", guard_fs=guard, matrix_sha256=matrix_hash(matrix),
                  assumptions_fs=options, options_sha256=digest(cells), input_sha256=digest(table),
                  output_sha256=digest(path), lean_seconds=elapsed, executable_sha256=digest(exe),
                  sources={p: digest(ROOT / p) for p in ("Pinwheel/Timing/Closure.lean",
                                                         "test/TimingScreen.lean", "scripts/timing_closure.py")},
                  counts=dict(Counter(selected.values())), qualified_timing=False,
                  scenarios={s: summarize({k: v for k, v in matrix.items() if k.startswith(s + "-")})
                             for s in scenarios})
    write(out / "screen.json", report)
    return selected, report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--timing", required=True, type=Path)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--guard-fs", type=int, default=5000)
    args = parser.parse_args()
    matrix = baseline(args.timing)
    out = fresh(args.tag)
    _, result = screen(out, matrix, args.guard_fs)
    print(out, result["scenarios"], result["counts"], result["lean_seconds"])


if __name__ == "__main__":
    main()
