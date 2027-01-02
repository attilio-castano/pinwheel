# A reply can be a new appointment

January 2. Follow the
[paired coverage proof](collective-cover.md#the-wire-can-check-an-unnamed-set-of-dates)
at `2bdcc6de` into the question that started
[consolidation](collective-language.md). What,
exactly, can one answer do before a host reads it?

## Try to close the loop with one rule

Give a site a set of earlier replies on a wire.
Each reply is a pulse at a numbered time. Wait
for the **first missing number**, and put a pulse
at that number on the next wire. Times on the
second wire have a fixed offset from those on the
first. This is the minimum excluded value, written
mex. No reply at zero gives zero. Replies at 2, 0,
1, 0 give 3. The site need never form the number
as a bit string. Can the extra work be just one
ordinary guard, one pulse instruction and HALT?

A natural example is [first-fit coloring](https://arxiv.org/pdf/1606.05480#page=2)
with numbers starting at zero. Each job takes the
first time not used by its earlier neighbors.
The question is whether a **single** site can
compute that rule for arbitrary degree in the
model, start the next job immediately, and avoid
a new scan of the whole palette at each level.
Also try starting with dates computed in another
language, especially the final credits of a
[Flow program](collective-cover.md). We need
a real handoff, and an account of which ordering
of tasks it supports. A single source's distinct
output pins, the number of separate input nets
and any timing signals must be costed.

## What should be true?

1. When consecutive pulses overlap, does the first
   hole occur at the intended number even with
   unequal delays? Test for a bound closed under
   composition, including fan-out and the first
   missing number being zero. Try it without a
   sampling signal. Then with one. Look for
   accumulation of timing errors or retiming.
2. Fix a common origin after the normal offset per
   stage. A late change cannot affect an earlier
   answer. Conjecture that on finite sets of dates
   this is the **only** restriction on finite
   acyclic compositions of mex. The clock here
   supplies an origin. Compare with
   [Smith's space-time algebra, p. 3](https://arxiv.org/pdf/2001.04242#page=3)
   which also asks for translation invariance.
   We allow dates relative to the schedule and
   will charge for any extra wait. Do not assume
   an unbounded algebraic operation fits on a chip.
3. Try a construction from tests of individual dates.
   Including all earlier constants in a query lets
   us ask for the absence of date k. Can every needed
   test be moved to a later date? Can we reconstruct
   a whole answer while keeping higher dates from
   interfering? Seek the minimum worst-case number
   of inputs per gate and any temporary dates above
   the output range. Try delaying the entire output
   alphabet. Find the least delay that suffices for
   an arbitrary prescribed table.
4. Seek examples where a network computes directly
   and costs less than a table compiler, workload
   transfer or repeated polling. Include an
   alternative with a processor that knows the
   whole problem already. Distinguish one-time
   placement, simultaneous control, RX, release
   and sensitivity to delays. Keep a failing test
   of the closed-loop assumption.

## Comparison

Use the [same small comparison limits](collective-language.md#comparison-contract),
one proof thread during the calendar replay,
and the existing mixed-installation bank after
it finishes. Start with Lean at the level of
intervals and date functions. Then test the
composition against a compiler, raw contacts and
actual packet schedules. Document the connected
replay decision separately before any larger run.
All clocks, delays, release and loading schedules
in this study are digital assumptions. No change
to the candidate or the running driver.

## Error follows the answer

[The first gap](../../Pinwheel/Collective/FlowDateFirst.lean)
gives an especially simple composition law. Take P
ticks between dates, maximum displacement D with
2D < P and pulses P+D ticks wide. Number relative
to a common start. Arm a listener at D. Its first
open sample is at

    Pk + D + z,          0 ≤ z ≤ D

where k is the first missing number. Write the new
pulse after a fixed response time H. The next layer
can use the same parameters, with origin advanced
by D+H. An alternative uses pulses P ticks wide and
polls once every P ticks at phase P−1. For D < P
that version gives the exact date with no remaining
displacement. The polling signal has to reach the
listener.

### Which wire delay matters?

[Line.inheritDelay](../../Pinwheel/Collective/FlowDateDelay.lean)
identifies z exactly. When k is zero, z is zero.
Otherwise it is the **largest displacement among
pulses at date k−1**. Every earlier date has ended
by Pk+D. No later date can begin until after the
latest possible opening. The predecessor's last
pulse covers the entire remaining delay. Even a
very late wire carrying date k+1 cannot hurt.
This proof only bounds the dates below k.

Suppose initial pulses are late by at most b ticks.
Each subsequent connection can add any delay from
zero to e ticks. The following invariant is closed
under composition.

    A pulse at date j is late by at most b + ej.

A child at date j can reach a receiver by b+e(j+1).
Only children with j < k matter, so we need
b+ek ≤ D. A zero result resets the uncertainty.
The induction counts **increasing dates**, even
on a path much longer than the number of dates.
One missed zero or an extra early transition would
invalidate it.

[Date.safe and Date.extend](../../Pinwheel/Collective/FlowDateWire.lean)
prove this invariant for finite derivations with
arbitrary branching. A gate with r inputs cannot
answer above r ([Date.bound](../../Pinwheel/Collective/FlowDateMex.lean)).
Hence b+er ≤ D is sufficient before knowing any
answers. Every legal input family gives a first
opening within the output bound. For example P=12,
D=5, b=1 and e=1 permit arbitrary depth with
fan-in four. This says nothing about the number
of outputs on a device. It assumes intervals of
fixed width translated as a whole, no early edges,
and alignment of all incoming wires to the same
local origin. A differently delayed rise and fall
needs another analysis. The level offset and
physical cost of alignment still count.

Local `flow-proof-299..302`, standard axioms. This
proof is at the pulse interface. Next test it at
the instruction boundary.
