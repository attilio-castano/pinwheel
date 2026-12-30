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

## Context and stronger target

The abstract one-spare idea has precedent.
[McAlister, Stephen and Vernitski, page 2](https://doi.org/10.1017/S0013091500000511)
give a two-generator embedding for the full transformation
semigroup, using a cycle and a map combining an exchange with
a collapse. They treat partial bijections separately in their
main theorem. We require the controls to come from one particular
change to a countdown on a clocked pin. Each choice also has to
work with fixed clocks, finite credits and two ordered TX words.
The raw transformations in the experiment are a rotation and a
modified saturating predecessor. Source checked 2026-12-30 UTC.

The three choices at `58a3f8b0` have an additional property.
In order of their passing samples the three words are nested.
Try programming any two maps independently with just one
unanimity decision, identical widths and a fixed number of
matches. Use the same checks and limits. Also test whether a
program with nonuniform match counts can still return the final
phase and total spend through its stop time.

### Compact five-state choices

Measure single-word and pair costs separately for k=5 in the
one-bit-per-frame model. Use the same five starting phases, spare,
clock, bit polarity, identical charge on every input and exact
common duration. For a pair, require every bit of the first word
to be at most the corresponding bit of the second, in logical
pass polarity. Include pairs of permutations, pairs involving
mergers and all pairs with a fixed identity alternative.

A short time can be tested by using operations on neighboring
states directly in a rotating coordinate system. Omit the join
across the cut between 4 and 0 until its cost is understood. If
a proposed construction cannot cover all targets, retain the
missing set or an example and test more general words. For
lower bounds, pruning a permutation search to distinct images
is safe. Pruning physical swaps that cross the cut needs a
proof or independent check.

Keep the existing graph cap. For whole-pair coverage partition
by the input equalities of each map. Once two inputs coincide
they cannot separate again. Each fixed pair of partitions
leaves at most 120² distinct injective assignments of their
respective blocks. Use bounded local partitions and compact
receipts, with fresh tags for partial trials. Check original
raw actions on the selected programs. No new simulations for
the modified rule.
