"""Cross-check the two examples of the public date language.

Use --tag with an unused name. Runs the executable Lean session model and
connected RTL on all examples. The optional gate comparison uses the pinned
guard-03 netlist. Use --prove to check all quoted RTL executions in Lean,
including the collision and controls. A single edit also works with --prove
on the example itself.
"""
import argparse
from concurrent.futures import ThreadPoolExecutor
from itertools import product
from pathlib import Path
import sys
import time

from collective import bank, demo_checks, demo_dates, flow_date_pins, parallel
from collective.checks import paired
from collective.dates import Date, Specification, Timing, probe
from collective.flow_date_install import install
from collective.toolchain import ROOT, fresh, save, setup, unchanged
from streaming_8x4_tt_rehearsal import digest, require
from streaming_transport import Opcode

sys.path.insert(0, str(ROOT))
from examples.second_spare import radio


def cases():
    program = radio()
    for delay in (0, 1):
        lags = dict.fromkeys(program.schedule.edges, delay)
        for a, b in product(range(4), repeat=2):
            job = program.load({"a": a, "b": b}, delays=lags)
            spare = sorted(set(range(4)) - {a, b})[1]
            yield f"radio-{delay}-{a}{b}", job, spare, False

    # Last safe arrival and first collision. Allow only this deliberate
    # violation to bypass Program.load's timing checks.
    program = radio(clock=Timing(last=4))
    s = program.schedule
    flight = dict.fromkeys(s.edges, 1)
    values = {"a": 0, "b": 0}
    flight[len(s.units)-1, 0] = 4
    yield "last", program.load(values, delays=flight), 2, False
    flight[len(s.units)-1, 0] = 5
    yield "collision", install(s, values, flight), 2, True

    # The unshifted requested answer for 2 is 0. Nothing distinguishes
    # 1 from 2 that early. Postpone both answers by one whole date.
    spec = Specification((Date("x", 2),), (((1,), 1), ((2,), 0)))
    require(spec.minimum() == 1, "Wrong causal delay")
    table = probe(spec.compile(), at=1)
    for x in (1, 2):
        yield f"table-{x}", table.load({"x": x}), 3-x, False


# Replay the invalid installation too, certifying its actual outcome and
# refuting the date contract. Never count failure to type-check as evidence.
COLLISION = """
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- Certify what happened. The queue contains a real zero despite the date mismatch.
example : (Timing.board measured).Certified (clock.trace measured) clock.horizon :=
  (Timing.board measured).certify
    (show clock.Isolated measured by decide +kernel)
    (show clock.Wired measured by decide +kernel)

example : ¬clock.Summary measured ∧ clock.answer = false ∧ (measured 4).date = 3 ∧
    (measured 3).date = 2 ∧ Timing.FirstTwo measured 2 3 := by
  unfold Timing.FirstTwo
  decide +kernel
"""

# On the (2, 0) input, name the particular obligation each edit breaks.
CONTROLS = """
def edit (atChip : Fin 5) (f : Card 5 → Card 5) (i : Fin 5) :=
  if i = atChip then f (measured i) else measured i

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

-- An ignored level at START can leave RX correct. Wiring must still catch it.
def early := edit 0 fun r => { r with inputs := r.inputs-1 }
example : clock.Isolated early := by decide +kernel
example : ¬clock.Wired early := by decide +kernel
-- A reserved bit cannot disappear when reading back a word.
def flipped := edit 0 fun r => { r with words := r.words.modify 0 (· + 2^63) }
example : (flipped 0).decode = none := by decide +kernel
example : ¬clock.Summary flipped := by decide +kernel
-- One-bit changes to local count and the actual output enable at START.
example : ¬clock.Summary (edit 0 fun r => { r with count := r.count+2 }) := by decide +kernel
example : ¬clock.Isolated (edit 0 fun r => { r with enables := r.enables+1 }) := by decide +kernel
-- A shifted tap changes the line even when the reader would return the same bit.
def shifted := edit 4 fun r => { r with taps := r.taps.map fun a => { a with delay := a.delay+1 } }
example : ¬clock.Wired shifted := by decide +kernel
-- Alter a label, first retained state, requested answer and read deadline.
example : ¬clock.Summary (edit 3 fun r => { r with date := 2 }) := by decide +kernel
example : ¬clock.Isolated (edit 2 fun r => { r with doneAt := r.doneAt-1 }) := by decide +kernel
example : ¬({ clock with answer := !clock.answer } : Timing).Isolated measured := by decide +kernel
example : ¬({ clock with horizon := 242 } : Timing).Summary measured := by decide +kernel
-- A delayed copy of pad 0 can reproduce pad 1 at this listener.
-- Even a perfect pin match can ask for an impossible passive board.
def copied := edit 3 fun r =>
  { r with taps := r.taps.map fun a =>
      if a.chip = 0 then { a with pin := 0, delay := 10 } else a }

example : ¬Pinwheel.Collective.Netlist.Passive (Timing.drivers copied) := by decide +kernel

example : ¬clock.Summary copied := by decide +kernel

example : clock.Wired copied := by decide +kernel

example : clock.Isolated copied := by decide +kernel

-- Counting the very same tap twice preserves digital levels and dates.
def repeated := edit 2 fun r => { r with taps := r.taps ++ r.taps }

example : Pinwheel.Collective.Netlist.Passive (Timing.drivers repeated) := by decide +kernel

example : clock.Wired repeated := by decide +kernel

example : ¬clock.Summary repeated := by decide +kernel
-- Two observations of the same producer cannot demonstrate a reservation.
example : ¬Timing.Reserves measured 2 2 := by decide +kernel
"""


def claim(name, job, traces, row):
    if name == "collision":
        return demo_dates.quote(job, traces, row) + COLLISION
    text = demo_dates.claim(job, traces, row)
    return text + CONTROLS if name == "radio-0-20" else text


def check(out, netlist, models, prove):
    start, files, compiler, vvp, info = setup(out, netlist, models)
    groups = {}
    refs = {}
    for name, job, spare, wrong in cases():
        groups.setdefault(job.wires, []).append((name, parallel.Run(job), wrong))
        print("Lean session", name, flush=True)
        traces, replies, report = bank.execute(None, name, job.images, job.wires, job.plans,
                                                job.length, joined=True, periods=job.periods)
        row = flow_date_pins.inspect(job, traces, wrong=wrong, evidence=(replies, report))
        require(row["logical"][-1] == spare and row["expected"] == int(spare != row["target"]),
                f"Different reference for {name}")
        refs[name] = row
    summary = bank.summary(refs.values())
    save(out / "sessions.json", refs)
    require(summary["sessions"] == 36 and summary["chip_edges"] < 1_000_000, "Unexpected test set")
    for k in (0, 1):
        paired(refs[f"radio-{k}-22"], refs[f"radio-{k}-20"], Opcode.START, 2 << 96, owner=0)
    require(refs["last"]["answer"] == 1 and refs["collision"]["answer"] == 0, "Missed timing control")

    checks = demo_checks.Checks()
    for kind, sources in files.items():
        root = out / kind
        root.mkdir()
        deadline = time.monotonic()+600

        def run(group):
            j, (wires, entries) = group
            print(kind, j, len(entries), flush=True)
            folder = root / str(j)
            machine, log = parallel.compile_network(compiler, vvp, sources, folder, wires)
            save(folder / "build.json", log)
            data = machine.run(folder / "replay", [run for _, run, _ in entries], deadline=deadline)
            rows, claims = {}, {}
            for (name, trial, wrong), traces in zip(entries, data, strict=True):
                row = flow_date_pins.inspect(trial.job, traces, wrong=wrong)
                require(row["trace"] == refs[name]["reference_sha256"], f"Pin disagreement on {name}")
                rows[name] = row
                if kind == "rtl":
                    claims[name] = claim(name, trial.job, traces, row)
            save(folder / "results.json", rows)
            if kind == "gates":
                for file in ("network.sv", "replay/stimulus.hex", "replay/pins.hex", "results.json"):
                    require(digest(folder / file) == digest(out / "rtl" / str(j) / file),
                            f"Different RTL and gate runs for {j} {file}")
            return claims

        with ThreadPoolExecutor(max_workers=4) as pool:
            for claims in pool.map(run, enumerate(groups.items())):
                for name, body in claims.items():
                    checks.add(name, body, kind="collision" if name == "collision" else "dates")
    unchanged(netlist, models, files, info)
    receipt = checks.write(out, refs)
    if prove:
        receipt = demo_checks.prove(out, receipt)
    save(out / "lean.json", receipt)
    save(out / "passed.json", dict(summary=summary, provenance=info, backends=list(files),
                                   proofs_checked=receipt["checked"],
                                   elapsed_seconds=round(time.monotonic()-start, 3)))
    print("PASS", summary, out)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", required=True)
    parser.add_argument("--prove", action="store_true")
    parser.add_argument("--netlist", type=Path)
    parser.add_argument("--models", type=Path)
    args = parser.parse_args()
    if bool(args.netlist) != bool(args.models):
        parser.error("Provide --netlist and --models together")
    if args.netlist:
        args.netlist, args.models = args.netlist.absolute(), args.models.absolute()
    check(fresh(args.tag), args.netlist, args.models, args.prove)
