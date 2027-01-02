"""Cross-check the two examples of the public date language.

Use --tag with an unused name. Runs the executable Lean session model and
connected RTL on all examples. The optional gate comparison uses the pinned
guard-03 netlist. Use --prove to check all quoted RTL executions in Lean,
including the collision and controls. A single edit also works with --prove
on the example itself.
"""
from functools import partial
from itertools import product
import sys

from collective import demo_dates, flow_date_pins, replay
from collective.checks import paired
from collective.dates import Date, Specification, Timing, probe
from collective.flow_date_install import install
from collective.toolchain import ROOT
from streaming_8x4_tt_rehearsal import require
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
    trials, expected = [], {}
    for name, job, spare, wrong in cases():
        expected[name] = spare
        trials.append(replay.Case(name, job, "collision" if wrong else "dates",
                                  partial(flow_date_pins.inspect, wrong=wrong), partial(claim, name)))

    def verify(refs):
        require(len(refs) == 36, "Unexpected test set")
        for name, row in refs.items():
            spare = expected[name]
            require(row["logical"][-1] == spare and row["expected"] == int(spare != row["target"]),
                    f"Different reference for {name}")
        for k in (0, 1):
            paired(refs[f"radio-{k}-22"], refs[f"radio-{k}-20"], Opcode.START, 2 << 96, owner=0)
        require(refs["last"]["answer"] == 1 and refs["collision"]["answer"] == 0, "Missed timing control")

    replay.check(out, netlist, models, prove, trials, verify)


if __name__ == "__main__":
    replay.main(__doc__, check)
