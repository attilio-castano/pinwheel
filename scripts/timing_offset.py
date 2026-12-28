"""Minimum host offset still needed after idealized private register changes.

Hold uses ±100 ps at the earliest projection over all archived locations,
both resistance extractions, independent arcs and 1 ps mixed reserve.
Setup retains all 39 debited constraints from the wider screen. Integer
femtoseconds, rounded down before adding an integer launch delay. This
bounds fixed effects on a measured graph, without predicting placement.
"""
import argparse
from collections import Counter
from pathlib import Path

from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import timing_budget as tb
import timing_capacity as cap
import timing_closure as tc
import timing_graph as tg
import timing_measure as tm
import timing_mixed as mix
import timing_networks as nets
import timing_proof as proof
import timing_region as region
import timing_shield as sh
import timing_slots as slots

MODULE = "Pinwheel.Timing.Offset"
# Deliberately allow even the bank-specific and input-leaf prices everywhere.
MENU = {**tc.LOCAL, **tm.TANDEM, **tm.LONG_LEAF}
BENCHMARKS = {
    "skew": "614ea4e54db90756dbfc75dfab2099be12e54b481706ee4a977d9ae754aec9db",
    "guard": "356b7db6474d3138d2d42b3cee61ba9bc036c746d0da1fb06b74e62c23dade7f",
}


def project(samples, records):
    """Raw input holds and the reset-only constraints before any private delays."""
    worst = slots.envelope(samples, False)
    charges, channels = {}, {}
    for pvt in tc.PVT:
        for src, dst in tb.COUNTS:
            if src in slots.PORTS:
                early = worst[pvt, src][0][0] - 100000
                correction = early * tg.FS - region.charge(samples, pvt, src)
                h, s = (records[5, pvt, src, dst, i][0] for i in (0, 1))
                charges[pvt, src, dst] = correction
                channels[pvt, src, dst] = ((h + correction) // tg.FS - sh.TARGETS["mixed"],
                                           s // tg.FS - sh.TARGETS["mixed"])
    last = min(4000000 - high[1] - 100000 for _, high in worst.values())
    return charges, channels, last


def reduce_paths(samples, partitions, records, fixed):
    """Recompute each launch minimum independently before comparing the per-pin rows."""
    charges, channels, _ = project(samples, records)
    by_channel, by_pin = {}, {}
    require(partitions.keys() == set(tc.PVT), "Lost a wire envelope")
    for pvt, (table, adjustments) in partitions.items():
        for src, dst in tb.COUNTS:
            expected = tb.changes((20000, 250, 0, 4000, 0, 4000), (src, dst))
            actual, cost = adjustments[src, dst]
            require((actual - region.charge(samples, pvt, src), cost) == expected, "Different launch baseline")
        for line in table.splitlines():
            src, dst, pin, _, hold, _, setup, _ = line.split("\t")
            if src not in slots.PORTS:
                continue
            key = pvt, src, dst
            a, b = adjustments[src, dst]
            h = (int(hold) + a + charges[key]) // tg.FS - sh.TARGETS["mixed"]
            s = (int(setup) + b) // tg.FS - sh.TARGETS["mixed"]
            u, v = by_channel.get(key, (h, s))
            by_channel[key] = min(h, u), min(s, v)
            by_pin[pin] = min(h, by_pin.get(pin, h))
    require(channels == by_channel and by_pin.keys() == fixed.keys(), "Class extrema or endpoint coverage changed")
    return {pin: (h, fixed[pin][1]) for pin, h in by_pin.items()}


def verify(points, fixed, channels):
    require(len(points) == 6051 and points.keys() == fixed.keys()
            and all(min(v) >= 0 for v in fixed.values()), "Need an intact passing baseline")
    require(all(s == fixed[p][1] for p, (_, s) in points.items()), "Different setup budget")
    require(min(h for h, _ in points.values()) == min(h for h, _ in channels.values()), "Different projected hold")
    require(all(h >= 0 for p, (h, _) in points.items() if not p.endswith("/D")), "An output also needs a delay")
    return {p: v for p, v in points.items() if p.endswith("/D")}


def thresholds(registers):
    """One witness for each common offset threshold. Unrestricted locations."""
    require(registers and all(s >= 0 for _, s in registers.values()), "Negative setup budget")
    choices = {"unchanged": lambda s: 0, "menu": lambda s: max(a for a, b in MENU.values() if b <= s),
               "equal": lambda s: s, "double": lambda s: s // 2, "triple": lambda s: s // 3}
    return {kind: max((-h - gain(s), p) for p, (h, s) in registers.items()) for kind, gain in choices.items()}


def native(registers, offset):
    return cap.native({pin: (h + offset, s) for pin, (h, s) in registers.items()}, 0, MENU)


def benchmark(name):
    root = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    path = name + "-offset.tsv"
    file_record(root, path, BENCHMARKS[name])
    return inputs(cap.unpack((root / path).read_text()), sh.benchmark(name, True), mix.parse(nets.benchmark(name)))


def inputs(points, fixed, records):
    _, channels, last = project(slots.benchmark(), records)
    registers = verify(points, fixed, channels)
    reset = [pair for (_, port, _), pair in sorted(channels.items()) if port == "rst_n"]
    require(len(reset) == 6 and last >= 0, "Missing reset setup or late launch budget")
    return registers, reset, last


def extract(wide, trial, dest, create):
    report = read_json(wide / "report.json")
    require("networks" in report and "row" not in report and report["cells"] is None
            and report["targets_fs"] == sh.TARGETS, "Need a measured 39-condition analysis")
    combined, primary, work = (tb.directory(report[k]) for k in ("networks", "mixed", "attempt"))
    file_record(combined, "report.json", report["alternate"])
    file_record(primary, "report.json", report["source"])
    file_record(wide, "joint.tsv", report["artifacts"]["joint.tsv"])
    fixed = cap.unpack((wide / "joint.tsv").read_text())
    partitions = {}
    matrix = sh.matrices(primary, work, combined, trial, partitions=partitions)
    debited = sh.debit(matrix, sh.TARGETS)
    require(len(debited) == 39 and all(tc.margins(debited, p, 0) == (-h, s) for p, (h, s) in fixed.items()),
            "Changed 39-condition reduction")
    records = mix.parse((combined / "limits.tsv").read_text())
    projected = reduce_paths(slots.benchmark(), partitions, records, fixed)
    args = inputs(projected, fixed, records)
    path = dest / "pins.tsv"
    text = cap.pack(projected)
    if create:
        with path.open("x") as stream:
            stream.write(text)
    require(path.read_text() == text, "Different private projection")
    status = dict(schema="pinwheel.timing-offset.v1", attempt=work.name, slots=slots.SHA,
                  screen=wide.name, source=digest(wide / "report.json"), solver=digest(tb.SOLVER),
                  artifacts={"pins.tsv": digest(path)}, qualified_timing=False)
    if create:
        write(dest / "report.json", status)
    require(read_json(dest / "report.json") == status, "Different offset provenance")
    return args


def reset_bounds(reset):
    h, s = (min(pair[i] for pair in reset) for i in (0, 1))
    require(s >= 0, "Reset setup fails before adding delay")
    return h, s


def render(registers, reset, wrong=False):
    limits = thresholds(registers)
    h, s = reset_bounds(reset)
    src = cap.basis_source(registers, MENU, MODULE) + f"""
open Pinwheel.Timing.Offset

theorem available : 0 ≤ worst Margin.setup first rest := by decide +kernel
"""
    claims = []
    for name, k in (("unchanged", "[]"), ("menu", "choices"), ("equal", 1), ("double", 2), ("triple", 3)):
        d = limits[name][0] - int(wrong)
        if isinstance(k, int):
            policy, score = f"price {k}", f"p.setup / {k}"
            apply = f"priced (first := first) (rest := rest) (basis checked) available (k := {k}) (by decide) d"
        else:
            policy, score = f"listed {k}", f"gain p.setup {k}"
            apply = f"catalogue (first := first) (rest := rest) (basis checked) available {k} d"
        src += f"""
theorem bound_{name} : worst (fun p => p.hold + {score}) first rest = {-d} := by decide +kernel
"""
        claims.append(f"""
theorem result_{name} (d : Int) :
    attainable (withLaunch ({policy}) d) 0 (flatten groups) ↔ ({d} : Int) ≤ d := by
  rw [{apply}, bound_{name}] <;> omega

#print axioms result_{name}
""")
    head, *tail = [f"⟨{a}, {b}⟩" for a, b in reset]
    src += f"""
deriving instance DecidableEq for Margin
def headReset : Margin := {head}
def otherReset : List Margin := [{', '.join(tail)}]

theorem cheapest : minima headReset otherReset = ⟨{h + int(wrong)}, {s}⟩ := by decide +kernel
"""
    if wrong:
        return src
    return src + "".join(claims) + f"""
theorem commonReset (d : Int) :
    (∃ e, withLaunch (price 1) d e ∧ ∀ m ∈ headReset :: otherReset,
      ∀ x, e.Covers m x → x.Meets 0) ↔ ({-h-s} : Int) ≤ d := by
  simp only [← minima_iff, cheapest]
  change works (price 1) d ⟨{h}, {s}⟩ ↔ _
  simp [price_iff (k := 1) (by decide)] <;> omega

#print axioms commonReset
"""


def certify(registers, reset):
    stats = thresholds(registers)
    status, log = proof.kernel(render(registers, reset))
    names = ["result_" + key for key in stats] + ["commonReset"]
    require(status == 0 and log.strip().splitlines() == [
        f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]" for name in names],
        "Offset proof failed: " + log[:500])
    # Lower all six thresholds by 1 fs on the same nondominated points.
    hard = {p: registers[p] for p in cap.partition(registers)}
    require({k: n for k, (n, _) in thresholds(hard).items()} == {k: n for k, (n, _) in stats.items()},
            "Different frontier")
    status, log = proof.kernel(render(hard, reset, True))
    require(status != 0 and log.count("error:") == log.count("Tactic `decide` proved") ==
            log.count("is false") == len(names), "Missed a 1 fs offset overclaim: " + log[:500])


def summary(args, offset=0, fast=False):
    registers, reset, last = args
    require(0 <= offset <= last, "Offset outside the nonnegative 4 ns launch budget")
    stats = thresholds(registers)
    h, s = reset_bounds(reset)
    if not fast:
        certify(registers, reset)
        limit, pin = stats["menu"]
        require("none" not in native(registers, limit).values() and native(registers, limit - 1)[pin] == "none",
                "Native screen disagrees at the 1 fs boundary")
    plan = native(registers, offset)
    counts = Counter(plan.values())
    require(counts["keep"] == sum(h + offset >= 0 for h, _ in registers.values())
            and (counts["none"] == 0) == (offset >= stats["menu"][0]), "Different offset repair counts")
    print(f"All borrowed locations, nominal {offset / 1000:.3f} ps ±100 ps, latest nominal {last / 1000:.3f} ps")
    print("Minimum nominal launch in ps for the following register delay assumptions")
    for name, (d, pin) in stats.items():
        print(f"  {name:10} {d / 1000:+10.3f}   {pin}")
    print(f"  One shared reset delay at equal price, reset paths alone   {(-h-s) / 1000:+.3f}")
    print("Native independent choices", dict(counts))
    return stats, plan


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    command = parser.add_mutually_exclusive_group(required=True)
    command.add_argument("--benchmark", choices=BENCHMARKS)
    command.add_argument("--wide", help="Reopen both extractions and the 39-condition screen")
    parser.add_argument("--offset-fs", type=int, default=0, help="Nominal launch for the independent repair plan")
    parser.add_argument("--screen-only", action="store_true", help="Run the native screen without kernel proofs")
    parser.add_argument("--tag")
    parser.add_argument("--trial", type=Path)
    parser.add_argument("--recheck", action="store_true")
    args = parser.parse_args()
    if args.benchmark:
        require(not (args.tag or args.trial or args.recheck), "Unexpected options with --benchmark")
        points = benchmark(args.benchmark)
    else:
        require(args.tag and args.trial, "Supply a tag and original extraction inputs")
        wide, trial = tb.directory(args.wide), args.trial.resolve(strict=True)
        dest = tb.directory(args.tag) if args.recheck else tc.fresh(args.tag)
        points = extract(wide, trial, dest, not args.recheck)
    summary(points, args.offset_fs, args.screen_only)
    print("Model only. Each private change needs a guaranteed net early gain and setup cost after routing.")


if __name__ == "__main__":
    main()
