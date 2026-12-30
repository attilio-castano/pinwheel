# What difference can one transition make?

## Question and comparison

[One repeated guard](collective-cycle.md) cannot exchange two
phases while leaving a third fixed. The [crossed pair](collective-feedback.md)
can. Which part of the guard rule would need to change to recover
that freedom on one stream? Start at `8a58f805`. Use the binary
phase rule and identical pre-edge sampling. When the next test
is still one tick away and the raw sample would **fail**, set
the phase to two. The normal rule sets it to zero.

Think of repeating two clocks of low, using the existing low
countdown, immediately before entering wait. The ordinary eligible
test and match cost stay unchanged. Check whether this one change
allows every map on k phases with stride k+1. Test the cost of
leaving no spare phase, using a one-clock hold instead, and
retaining the existing rule. Keep the entry, engine, instruction
encoding, simulation fixtures and physical flows untouched. This
is a mathematical comparison with a hypothetical guard.

## Test plan

Let A denote a passing tick and B a failing tick. Try two frames
of k clocks each, `P` containing k passes and `R` containing a
miss only in the last position. Try replacing RR by PR and RRR
by PPR. Check all starting phases 0 through k−1, the spare k,
elapsed time, exact credit use and preservation of the frame
boundary. Seek conditional words with the same charges and
duration, and a compositional construction for arbitrary functions.
Try to minimize the common frame count at k=5 by exact search,
with a constant charge and with the credit constraint relaxed.
Count program bits, guard ticks, selector wires, startup and
observable state. Compare the precise contracts with the crossed
pair, including cases where the pair does more.

Check the conjectures with direct raw execution, a separately
derived frame action and Lean. Test whether an existing TX
instruction plus a tied output can generate a frame with only one
variable tick. Verify ideal pins if possible. Treat the change
as a model outside the existing RTL. A branch in the low phase
can affect loading and critical paths. No area, frequency, power
or compatibility claims.

Use the [local limits](collective-protocols.md#initial-allocation)
and separate tags under `build/collective/`. Budget single-process
small graphs up to two million states, deterministic tests through
the finite duration range, proof builds and an optional short
TX waveform replay from the existing [500,000 edge allocation](collective-weights.md#experiment).
Stop or split searches at the size cap, resource pressure or an
unexpected disagreement. No simulator time for a modified chip.
