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
