"""Compare Lean's 22 installed programs with the Python launch and wiring.

    lake --no-cache build Pinwheel.Collective.FlowQuietTrace
    PYTHONPATH=scripts python3 -m collective.quiet_images

128 complete installations exercise every private column in each position.
"""
import json
from pathlib import Path
import subprocess

from streaming_wire_cases import require

from . import quiet, quiet_pins
from .showcase import Directory


ROOT = Path(__file__).resolve().parents[2]


def cards(net):
    return [[image.idle_levels, image.idle_enabled, quiet_pins.start(plan), *image.words]
            for image, plan in zip(net.images, net.plans, strict=True)]


def wires(net):
    return [[[[t.chip, t.pin, t.delay] for t in line] for line in pair] for pair in net.wires]


def rule(name):
    return {"avoid(1)": ".avoid1", "needs(1)": ".needs1", "free": ".free",
            "avoid(0)": ".avoid0", "needs(0)": ".needs0"}[name]


def claim(key, net, row, *, probe=None):
    """A kernel check for the *actual* words, operands and taps of one edit.

    The measured pin comparison stays a separate test. Never apply the
    bounded-delay theorem to a broken layout.
    """
    a, b, q = row["masks"]
    table = list(row["table"])
    job, crew = row["choices"]
    expected = "true" if row["expected"] else "false"
    setup = (f"B2.ask {b} {rule(probe)}" if probe is not None else
             f"standard ⟨{a}, {b}, {table}, {q}⟩")
    header = f"""
namespace Case{key}
open Pinwheel.Collective.Flow.Quiet.Machine

def input : Setup := {setup}

example : (selected input, winner input, answer input) =
    ({job}, {crew}, {expected}) := by decide +kernel

-- Levels, enables, START count and words of every port, in order.
example : ports.map (fun i =>
    let c := image input i
    [c.program.idle.levels.toNat,c.program.idle.enabled.toNat,count input i] ++
    c.words.map BitVec.toNat) =
    {cards(net)} := by decide +kernel
"""
    slip = net.wires == quiet.wiring(quiet.late_blocker)
    if not row["certified"] and not slip:
        return header + f"""
-- A tap takes three ticks. The preceding calculation is the specification.
-- Digital observation only, outside the guarantee. RX {row["answer"]} at {row["sample"]}.
end Case{key}
"""
    delays = set(t.delay for pair in net.wires for line in pair for t in line)
    if slip:
        lag = "B2.slip 0"
    elif len(delays) == 1:
        lag = f"ordinary fun _ _ => {next(iter(delays))}"
    else:
        lag = "ordinary fun (src,pad) dst => .ofNat 3 (ports.idxOf src + 2*pad.val + ports.idxOf dst)"
    observed = "true" if row["answer"] else "false"
    job, crew = row["observed"]
    return header + f"""
def lag : Board := {lag}

-- The sources, pads and delays at both inputs of every port.
example : ports.map (fun i => ([0,1] : List (Fin 2)).map fun k =>
    (taps lag i k).map fun j => [ports.idxOf j.chip,j.pin.val,j.delay]) =
    {wires(net)} := by decide +kernel

-- Actual route, including any erased rule.
example : (selected input lag, winner input lag, answer input lag) =
    ({job}, {crew}, {observed}) := by decide +kernel

example : (vacancyTime input lag, receiveTime input lag) =
    ({row["vacancy"]}, {row["sample"]}) := by decide +kernel

-- A theorem about a connected Ready execution, without assumed raw inputs.
example (s : History) (run : Connected input lag (once input) s) :
    (s 580 .rx).rx.Contents [Pinwheel.Collective.Comparison.bit {observed}] := by
  have bit : answer input lag = {observed} := by decide +kernel
  rw [← bit]
  exact B2.bitAt run
end Case{key}
"""


def series(key, net, row):
    from .dial_trials import PROBES, transfers
    from .showcase import BOOK

    checks, bits = [], []
    for j, one in enumerate(transfers(net, row["name"])):
        case = f"{key}_{j}"
        trial = dict(row["rounds"][j], masks=(*PROBES[j], 2), table=BOOK.eligible)
        checks.append(claim(case, one, trial, probe=row["name"]))
        bits.append(f"(answer Case{case}.input Case{case}.lag)")
    checks.append(f"""
open Pinwheel.Collective.Flow.Quiet.Machine in
example : B2.decodeBits
    {" ".join(bits)} =
    some {rule(row["identified"])} := by decide +kernel
""")
    return "".join(checks)


def check(lines):
    columns = [set() for _ in range(3)]
    requests = [set() for _ in range(2)]
    masks = set()
    for seed, row in zip(range(128), lines, strict=True):
        a, b, mask, *book = row["desk"]
        for i, values in enumerate(columns):
            values.add(tuple(v >> i & 1 for v in book))
        for values, bits in zip(requests, (a, b), strict=True):
            values.add(bits)
        masks.add(mask)
        jobs = Directory(3, tuple(book))
        net = quiet.install(a, b, mask, jobs, lag=lambda i, p, j: (seed+i+2*p+j) % 3)
        require(row["cards"] == cards(net), f"Different images or START counts in case {seed}")
        require(row["wires"] == wires(net), f"Different taps in case {seed}")
        _, _, found = quiet_pins.forecast(net, a, b, mask, jobs)
        match = [*found["observed"], found["vacancy"], found["sample"], found["answer"]]
        require(row["contacts"] == match, f"Different contacts in case {seed}")
    require(all(len(c) == 128 for c in columns), "Missing column")
    require(all(r == set(range(64)) for r in requests) and masks == set(range(16)), "Missing input")


def main():
    result = subprocess.run(["lake", "--no-cache", "env", "lean", "--run", "scripts/QuietImages.lean"],
                            cwd=ROOT, check=True, text=True, stdout=subprocess.PIPE, timeout=120)
    check(map(json.loads, result.stdout.splitlines()))
    print("PASS  128 installations • all image words, START operands, taps, contacts and answers")


if __name__ == "__main__":
    main()
