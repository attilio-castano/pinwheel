"""Quote a ballot, including one with a timing fault, for closed Lean replay."""

from streaming_wire_cases import require

from .cadence_pins import ACCEPT
from .quiet_pins import start


def packed(samples, width):
    require(all(0 <= x < 1 << width for x in samples), "Pin group out of range")
    return sum(x << (width*t) for t, x in enumerate(samples))


def claim(run, traces, row):
    b = row["ballot"]
    low = b["low"]
    horizon = low + 6 if b["style"] == "simple" else 3*low + 12
    edges = slice(ACCEPT, ACCEPT+horizon+1)
    entries = []
    for tr, im, plan, words, raw, stop, bit in zip(
            traces, run.job.images, run.job.plans, row["words"], row["raw"],
            row["retained"], row["decisions"], strict=True):
        load = [str(im.idle_levels), str(im.idle_enabled), str(start(plan)), *("0x"+w for w in words)]
        levels = packed(tr.column(19)[edges], 2)
        enable = packed(tr.column(16, True)[edges], 3)
        label = "none" if bit is None else "some true" if bit else "some false"
        entries.append(f"⟨[{', '.join(load)}],\n     0x{levels:x}, 0x{enable:x}, {raw}, {stop}, {label}⟩")
    vector = ",\n    ".join(entries)
    # No later action can influence the checked prefix.
    wave = b["wave"][:horizon+1]
    require(wave and not set(wave)-{"0", "1"}, "Unknown fault script")
    return f"""import Pinwheel.Collective.ReplayVote
open Pinwheel.Collective.Replay

-- Mask, program, LOW clocks, faulty device, sink script,
-- honest delay, late receiver (0 for none), passive listener.
def election : Setup :=
  ⟨{b["proposals"]}, .{b["style"]}, {low}, {b["fault"]}, "{wave}",
    {b["lag"]}, {b["late"]}, {str(b["listen"]).lower()}⟩

-- Each load starts with idle levels, enables and START count.
-- Packed inputs (2 bits/tick), pre-edge enables (3 bits/tick),
-- contacts, first retained tick, local decision. Tick zero is START.
def measured (i : election.Port) : Row :=
  let rows : Vector Row {len(entries)} := #v[{vector}]
  rows.get i

example : election.Checked measured := by
  apply Setup.check <;> decide +kernel
"""
