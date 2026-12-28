"""Find the largest common guard for standalone private register repairs.

The first bound charges the catalogue of net delay changes. The second
allows every ideal nonnegative integer delay. Timing at outputs is kept
separate. There is no assumption that repairs can actually be placed.
"""
import argparse
from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import tempfile

from streaming_8x4_tt_rehearsal import file_record, read_json, require
import timing_budget as tb
import timing_closure as tc
import timing_proof as proof

BENCHMARKS = {
    "frozen": "80dad13663c2241fa6cd84db3b283bd6ecbbbe021b8bd7767858da8a1c602d04",
    "skew": "53f7f685f310a3a60961c26b700e6f152df692c3cf4965c8ad9bb23244be5886",
    "guard": "4dc2d34611c0befc3e351ec3aecadc7d8177247e9816ed1ca55cff5f0486c946",
    "widen": "86d1411f10861ecea422a5224d16cb82c81b2537e662c213d5d51dde6424d91f",
    "shield": "d28a379d8f65be1efaf9967c729659129f3cd7bb71bdb836b719c4e079419e3d",
}
# Includes every keep and both restricted placement choices before mapping
# buf_close to buf_1 in compact-01. Pin names and choices, one per line.
COMPACT = "aa41050e1fa9a2916427e0f019644a40612b8543dad647da3be67b1c94b77198"
MODULE = "Pinwheel.Timing.Reserve"


def pack(points):
    """One pair per endpoint, in order. Label the first pin of each batch."""
    pins = sorted(points)
    require(hashlib.sha256(("\n".join(pins) + "\n").encode()).hexdigest() == tc.ENDPOINTS,
            "Missing or substituted pin")
    lines = []
    for i in range(0, len(pins), 16):
        part = pins[i:i + 16]
        lines.append("\t".join([part[0], *(f"{h},{s}" for h, s in map(points.get, part))]))
    return "\n".join(lines) + "\n"


def pin_names():
    # Frozen register name ranges, checked against the full endpoint digest.
    pins = [f"engine.{region}._{n:04d}_/D"
            for region, first, last in (("core", 387, 5022), ("frontend", 218, 1620))
            for n in range(first, last + 1)]
    pins.extend(f"{name}[{n}]" for name, count in (("uio_oe", 3), ("uio_out", 3), ("uo_out", 6))
                for n in range(count))
    return pins


def unpack(text):
    pins = pin_names()
    values = [tuple(map(int, pair.split(","))) for line in text.splitlines() for pair in line.split("\t")[1:]]
    points = dict(zip(pins, values, strict=True))
    require(pack(points) == text, "Noncanonical endpoint order or encoding")
    return points


def partition(rows):
    """Sweep in order of increasing hold. Each new minimum setup starts a group."""
    groups = {}
    key = None
    for pin in sorted(rows, key=lambda p: (rows[p], p)):
        if key is None or rows[pin][1] < rows[key][1]:
            key = pin
            groups[key] = []
        else:
            groups[key].append(pin)
    return groups


def bounds(rows, menu=tc.LOCAL):
    require(menu.get("keep") == (0, 0), "Expected the unchanged option")

    def score(p):
        h, s = rows[p]
        return max(min(h + x, s - y) for x, y in menu.values()), min(s, (h + s) // 2)

    return tuple(min((score(p)[i], p) for p in rows) for i in (0, 1))


def basis_source(rows, menu, module=MODULE):
    def pair(value):
        return f"⟨{value[0]}, {value[1]}⟩"

    def values(entries):
        return "[" + ", ".join(map(pair, entries)) + "]"

    grouped = partition(rows)
    first, *rest = grouped
    definitions = []

    def blocks(members):
        names = []
        for i in range(0, len(members), 64):
            name = f"block{len(definitions)}"
            definitions.append(f"def {name} : List Margin := {values(map(rows.get, members[i:i + 64]))}")
            names.append(name)
        return "List.flatten [" + ", ".join(names) + "]"

    groups = ",\n  ".join(f"⟨{pair(rows[p])}, {blocks(members)}⟩" for p, members in grouped.items())
    chunks = "\n".join(definitions)
    options = values(v for k, v in menu.items() if k != "keep")
    return f"""import {module}
open Pinwheel.Timing.Closure Pinwheel.Timing.Reserve
set_option maxHeartbeats 8000000
set_option maxRecDepth 24576

{chunks}

def groups : List Group := [{groups}]
def choices : List Effect := {options}
def first : Margin := {pair(rows[first])}
def rest : List Margin := {values(map(rows.get, rest))}

theorem checked : groups.all Group.check = true := by
  decide +kernel
"""


def render(rows, cells, ideal, menu=tc.LOCAL):
    return basis_source(rows, menu) + f"""
theorem catalogueBound : worst (fun p => best p choices) first rest = {cells} := by
  decide +kernel

theorem idealBound : worst ideal first rest = {ideal} := by
  decide +kernel

theorem reserveLimits (g : Nat) :
    (attainable (listed choices) g (flatten groups) ↔ (g : Int) ≤ {cells}) ∧
    (attainable delay g (flatten groups) ↔ (g : Int) ≤ {ideal}) := by
  simpa only [catalogueBound, idealBound] using
    limits (first := first) (rest := rest) (basis checked) choices g

#print axioms reserveLimits
"""


def native(rows, guard, menu=tc.LOCAL):
    """Reproduce the per-pin repair list on the exact reduced windows."""
    require(guard >= 0, "Negative guard")
    exe = tc.ROOT / ".lake/build/bin/timing_screen"
    inputs = {"minima": {p: ("pin", h, s) for p, (h, s) in rows.items()}}
    with tempfile.TemporaryDirectory() as scratch:
        table, cells = (Path(scratch) / name for name in ("pairs.tsv", "cells.tsv"))
        table.write_text("endpoint\tminima\n" + "".join(f"{p}\t{h},{s}\n" for p, (h, s) in rows.items()))
        cells.write_text("".join(f"{c}\t{x}\t{y}\n" for c, (x, y) in menu.items()))
        result = subprocess.run([exe, table, cells, str(guard)], check=True, capture_output=True,
                                text=True, timeout=60)
    return tc.verify_choices(result.stdout, inputs, menu, guard)


def control(rows, limit, ideal, menu=tc.LOCAL):
    # Relax each frontier bound by one fs. All cells are still available.
    hard = {p: rows[p] for p in partition(rows)}
    for x, y in ((limit + 1, ideal), (limit, ideal + 1)):
        code = render(hard, x, y, menu).split("theorem reserveLimits", 1)[0]
        status, error = proof.kernel(code)
        require(status != 0 and "Tactic `decide` proved" in error and "is false" in error,
                "Missed a 1 fs reserve overclaim")


def check(points, guard, menu=tc.LOCAL):
    registers = {p: v for p, v in points.items() if p.endswith("/D")}
    outputs = min((min(v), p) for p, v in points.items() if p not in registers)
    require(len(registers) == 6039 and len(points) == 6051, "Wrong chip")
    cells, ideal = bounds(registers, menu)
    status, log = proof.kernel(render(registers, cells[0], ideal[0], menu))
    require(status == 0 and log.strip() == "'reserveLimits' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Capacity proof failed: " + log[:500])
    control(registers, cells[0], ideal[0], menu)
    plan = native(registers, guard, menu)
    require(("none" not in plan.values()) == (guard <= cells[0]), "Native screen disagrees with reserve limit")
    return cells, ideal, outputs, plan


def compact(plan):
    encoded = "".join(f"{p}\t{v}\n" for p, v in sorted(plan.items())).encode()
    require(hashlib.sha256(encoded).hexdigest() == COMPACT, "Initial 15 ps placement choices changed")


def frozen(timing):
    matrix = tc.baseline(timing)
    points = {p: tuple(min(case[p][i] for case in matrix.values()) for i in (1, 2))
              for p in next(iter(matrix.values()))}
    require(points == benchmark("frozen"), "Frozen summaries changed")
    return points


def benchmark(name):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    file = name + "-pins.tsv"
    file_record(folder, file, BENCHMARKS[name])
    return unpack((folder / file).read_text())


def reconcile(points, limits):
    h, s = map(min, zip(*points.values(), strict=True))
    require((250000 + h, 19750000 - s) == tuple(limits[:2]), "Minima do not match the chip limits")


def measured(folder):
    record = read_json(folder / "report.json")
    require(record["schema"] == "pinwheel.timing-stress.v1", "Expected a complete stress report")
    file_record(folder, "pins.tsv", record["artifacts"]["pins.tsv"])
    points = unpack((folder / "pins.tsv").read_text())
    reconcile(points, record["limits_fs"])
    return points


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--benchmark", choices=BENCHMARKS)
    group.add_argument("--stress", help="Verified timing_stress run under build/lean-timing")
    group.add_argument("--timing", type=Path, help="Rebuild and compare the frozen benchmark from the rehearsal")
    parser.add_argument("--guard-fs", type=int, default=30000)
    parser.add_argument("--screen-only", action="store_true", help="Run the native choice check without kernel proofs")
    parser.add_argument("--pin", action="append", default=[], help="Also display the decision for this D pin")
    args = parser.parse_args()
    points = (benchmark(args.benchmark) if args.benchmark else
              frozen(args.timing) if args.timing else measured(tb.directory(args.stress)))
    require(args.guard_fs >= 0 and all(p in points and p.endswith("/D") for p in args.pin),
            "Expected nonnegative guard and known register inputs")
    targets = ["timing_screen"] if args.screen_only else [MODULE, "timing_screen"]
    subprocess.run(["lake", "build", *targets], cwd=tc.ROOT, timeout=300, check=True)
    if args.screen_only:
        plan = native({p: v for p, v in points.items() if p.endswith("/D")}, args.guard_fs)
    else:
        cells, ideal, outputs, plan = check(points, args.guard_fs)
        for kind, (value, pin) in (("Catalogue", cells), ("Ideal", ideal), ("Unchanged outputs", outputs)):
            print(kind, "limit (fs)", value, "at", pin)
    if args.guard_fs == 15000 and (args.timing or args.benchmark == "frozen"):
        compact(plan)
        print("Matched all 6,039 decisions in the original compact screen.")
    print("Independent D options at", args.guard_fs, "fs", dict(Counter(plan.values())))
    for pin, entry in plan.items():
        if entry == "none" or pin in args.pin:
            h, s = points[pin]
            print(pin, entry, "need (fs)", args.guard_fs - h, "setup room (fs)", s - args.guard_fs)
    print("Bounds assume independent net effects at each register. Site and wiring checks are separate.")
