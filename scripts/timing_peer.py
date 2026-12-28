"""Bound a repeating SPI or JTAG bit on the 8×4 from both path directions.

Use the stock fixed-arc partition at 20 ns. The outgoing macro clock is
uio_out[1] and the raw return pin is ui_in[3]. Pair every output corner
and polarity with every input corner and polarity, including different
corners. The external loop includes both trips through the wrapper.
"""
import argparse

from streaming_8x4_tt_rehearsal import file_record, read_json, require
import timing_budget as tb
import timing_closure as tc
import timing_proof as proof

BENCHMARKS = {
    "frozen": "6bf26f22006dfc667f5e07f71277f3807d09eaca8b5b995abaaa2d4b22e779d7",
    "protect": "3c2a6b543e008a9d673889ba11504a5fe7241b0f119b03f070d4441f83cc57ef",
    "margin": "3eabf61bbfa2ae214a5d2dbd5e66609e2ddaf1e99ca995ea6d9fef4280e0f957",
    "return": "ede2a2a0212889d96ea22c45ba61c36090ee9eb6e28d676cbf7e21e78f694e10",
    "aperture": "682628a8b4c85e327011144248cec6912fb70aa97ce359c215969f07120e31db",
    "drive": "c4c42e3e0198894dd346313afb7b346e1d75022739640f625bab81bd283d263e",
    "shield": "3d6b486bc25f9a2f9d6dfb00e55bd2dbcc72720fcb9011904f793b26e3254210",
    "widen": "c60bd5e9fa0d89c23a722ed453873f927fadfedef0adaa617dee414a48db1107",
    "skew": "af9a44a99a585415055092b57611b1752bdd1a3c0d8d033d87afd6ed1a5d2530",
    "guard": "40320f2a05210597b19c57bb7e78a5c291d34aa6a2f17560e9422ed37aad8c96",
}
P = 20000 * tb.PS
IO = 4000 * tb.PS


def extract(folder):
    record = read_json(folder / "report.json")
    require(record["schema"] == tb.SCHEMA, "Wrong path table")
    rows = []
    for corner in tc.CORNERS:
        file_record(folder, corner + ".tsv", record["cases"][corner]["paths"])
        inputs, outputs = {}, {}
        for line in (folder / (corner + ".tsv")).read_text().splitlines():
            group, dest, pin, edge, h, hs, s, ss = line.split("\t")
            if group == "ui_in[3]":
                require(dest == "register" and pin == "engine.core._2263_/D" and hs == ss == group
                        and edge not in inputs, "Unexpected sampler path")
                inputs[edge] = int(h) - IO, int(s)
            if group == "internal" and pin == "uio_out[1]":
                require(dest == "port" and hs == ss == "engine.core._2106_/Q" and edge not in outputs,
                        "Unexpected protocol clock")
                outputs[edge] = int(s)
        require(inputs.keys() == outputs.keys() == {"0", "1"}, "Incomplete peer paths")
        for edge in sorted(inputs):
            h, s = inputs[edge]
            rows.append(f"{corner}\t{edge}\t{h}\t{s}\t{outputs[edge]}")
    return "\n".join(rows) + "\n"


def benchmark(name):
    folder = tc.ROOT / "test/fixtures/streaming-8x4-timing"
    filename = name + "-peer.tsv"
    file_record(folder, filename, BENCHMARKS[name])
    return (folder / filename).read_text()


def pairs(text):
    points = {}
    for line in text.splitlines():
        c, edge, h, s, clock = line.split("\t")
        require(c in tc.CORNERS and edge in ("0", "1") and (c, edge) not in points, "Invalid peer case")
        points[c, edge] = int(h), int(s), int(clock)
    require(len(points) == 2 * len(tc.CORNERS), "Incomplete peer coverage")
    return [(h, s + out) for h, s, _ in points.values() for _, _, out in points.values()]


def render(points, h, s):
    values = [f"⟨{a}, {b}⟩" for a, b in points]
    return f"""import Pinwheel.Timing.Aperture
open Pinwheel.Timing.Aperture Pinwheel.Timing.Boundary Pinwheel.Timing.Closure
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
deriving instance DecidableEq for Margin
def head : Margin := {values[0]}
def tail : List Margin := [{', '.join(values[1:])}]

theorem observed : worst head tail = ⟨{h}, {s}⟩ := by
  decide +kernel

theorem peer (a b d r : Int) (g : Nat) (order : a ≤ b) :
    (∀ m ∈ head :: tail, ∀ t, a ≤ t → t ≤ b →
      stable m {2*(P-IO)} t d r g) ↔
    d + g + g ≤ a - ({2*(P-IO)-s} : Int) ∧ b - ({h} : Int) + g ≤ r := by
  rw [interval head tail _ _ _ _ _ _ order, observed]
  dsimp only
  omega

#print axioms peer
"""


def check(text):
    points = pairs(text)
    h, s = map(min, zip(*points))
    status, log = proof.kernel(render(points, h, s))
    require(status == 0 and log.strip() == "'peer' depends on axioms: [propext, Classical.choice, Quot.sound]",
            "Failed peer timing certificate: " + log[:300])
    bad = render(points, h, s + 1).split("theorem peer", 1)[0]
    status, error = proof.kernel(bad)
    require(status and "Tactic `decide` proved" in error and "is false" in error, "Incorrect return margin accepted")
    return h, s


def window(bounds, cycles=5, reserve_ps=0):
    """The raw pin must be valid both three and two core edges before use."""
    require(cycles >= 3 and reserve_ps >= 0, "Invalid interval or reserve")
    h, s = bounds
    g = reserve_ps * tb.PS
    return (cycles - 3) * P - 2 * (P - IO) + s - 2 * g, (cycles - 2) * P - h + g


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--budget", help="Saved verified budget tag. Reopen the endpoint partitions")
    parser.add_argument("--benchmark", choices=BENCHMARKS, help="Portable input or cross-check against --budget")
    parser.add_argument("--cycles", type=int, default=5)
    parser.add_argument("--guard-ps", type=int, default=0)
    args = parser.parse_args()
    require(args.budget or args.benchmark, "Supply a budget or benchmark")
    text = extract(tb.directory(args.budget)) if args.budget else benchmark(args.benchmark)
    if args.budget and args.benchmark:
        require(text == benchmark(args.benchmark), "Wrong clock or sampler observations")
    delay, change = window(check(text), args.cycles, args.guard_ps)
    print(f"Clock-out to raw input at most {delay/tb.PS:.8f} ps, stable through {change/tb.PS:.8f} ps from launch.")
    print("Fixed 20 ns core, raw capture at E−3 and E−2. Kernel rejected the incorrect setup margin.")
