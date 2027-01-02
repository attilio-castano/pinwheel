"""Quote one connected run, taking the operands from the actual wiring."""
from streaming_wire_cases import require

from .bank import start
from .demo_checks import packed, words
from .slots import ACCEPT


def quote(job, traces, row):
    s = job.schedule
    n = len(job.images)
    require(s.preload and n == len(s.units)+1 and job.periods == (1,)*n, "Expected a preloaded date program")
    edges = slice(ACCEPT, job.release+1)
    cards = []
    for i, (image, port, tr, pair) in enumerate(zip(job.images, job.plans, traces, job.wires, strict=True)):
        x, y = pair
        require(not y and not image.idle_enabled and not image.idle_levels and not any(tr.column(15)),
                "Expected released idle and low levels")
        taps = ", ".join(f"⟨⟨{a.chip}, by decide⟩, ⟨{a.pin}, by decide⟩, {a.delay}⟩" for a in x)
        if i == n-1:
            date, tick, offsets = row["target"], row["sample"], []
        else:
            date, tick, offsets = row["logical"][i], row["starts"][i], list(row["offsets"][i])
        origin = row["origins"][min(i, n-2)]
        done = tr.stops()[0] + 1 - ACCEPT
        inputs = packed(tr.column(19)[edges], 2)
        enables = packed(tr.column(16, True)[edges], 3)
        cards.append(f"""⟨{words(image.words)}, {start(port)}, [{taps}],
      {date}, {origin-ACCEPT}, {tick-ACCEPT}, {offsets}, {done},
      0x{inputs:x}, 0x{enables:x}⟩""")
    data = ",\n    ".join(cards)
    return f"""import Pinwheel.Collective.ReplayDates
open Pinwheel.Collective.Replay.Dates

-- Period, slack, last tick, RX (false means the requested date).
def clock : Timing := ⟨{s.clock.period}, {s.clock.slack}, {job.release-ACCEPT}, {str(bool(row['answer'])).lower()}⟩

-- Words, local START count and taps (chip, pad, delay).
-- Date, origin, pulse start or probe sample, output offsets, first retained tick.
-- Raw inputs (two bits/tick) and enables (three). Low bits hold START acceptance.
def measured (i : Fin {n}) : Card {n} :=
  let rows : Vector (Card {n}) {n} := #v[{data}]
  rows.get i
"""


def reservations(job):
    """Same announcing chips plus one reservation. Lean rechecks the relation."""
    parents = [frozenset(a.chip for a in x) for x, _ in job.wires[:-1]]
    return [(i, j) for j, line in enumerate(parents) for i in sorted(line)
            if parents[i] and line == parents[i] | {i}]


def claim(job, traces, row):
    pairs = reservations(job)
    statement = "theorem session" if pairs else "example"
    checks = "".join(f"""
example : Timing.FirstTwo measured {i} {j} :=
  Timing.Checked.reserve clock measured session (by decide +kernel)
""" for i, j in pairs)
    return quote(job, traces, row) + f"""
set_option maxRecDepth 16384 in
set_option maxHeartbeats 5000000 in
{statement} : clock.Checked measured := by
  apply Timing.check <;> decide +kernel
{checks}"""
