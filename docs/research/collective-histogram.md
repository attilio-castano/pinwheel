# Two stop times for a joint histogram

The [short tour](collective-five.md#is-balancing-both-counters-the-expensive-part)
gave an unexpected second statistic. Let g positions be public.
Every sender can supply role A, B, both or neither at each position.
A position's joint offer is the union over senders. Can we recover
the entire four-bin histogram from **two BUSY falls** while using
the state of the two guards as an independent register?

## Plan before testing

Hold the crossed guards, four-clock symbols, open-drain fan-in and
common timetable fixed. No changes to the core. No host decisions
between start and finish. Absolute stop times are relative to the
known data boundary. Compare with two role bits per position and
a local histogram, a known-phase program, and the simpler
[coverage fold](collective-union.md). Charge all transmitted
symbols and service requirements. No electrical or device-speed
claim. Use the existing local [limits](collective-protocols.md#initial-allocation).

1. Take one tour five times. One C fee vector over joint results
   AB, B only, A only, empty is (205, 200, 204, 197). E is
   (108, 107, 107, 107). Test the two resulting linear equations
   for joint counts. Predict the first alias. Keep an arbitrary
   five-valued register live across the whole scan. Use the
   [terminal decoder](collective-readout.md) to recover it.
2. Trade the free register for a count modulo five. Alternatively
   choose a different tour or a product of tours. For any returning
   step with four possible pairs of scalar costs, express the
   shortest nonzero integer relation preserving totals in terms
   of the three column differences. Derive the largest identifiable
   batch with known g, both with and without a rotating phase.
   Prefer exact bounds. Look for an economical way of carrying a
   coarse result and its arithmetic remainder at once.
3. Search the host recurrence for schedules within one public
   transfer. Compare the maximum unambiguous batch and total
   communication, with and without a preloaded phase. Try the
   minimal E tours, pairs of independent E and C charges, and
   all one-request words up to a stated width if tractable.
   Try treating both charge channels as outputs without requiring
   either of them to be a particular count. Seek an explicit
   gain from mixing the counters. Preserve every failed boundary.
   Check the decoded bins independently. Include phase and fee
   predictions at the raw clock recurrence before pin work.
4. Budget up to 30 minutes of single-thread search for this
   arithmetic and recurrence study. Stop before 1,950,000 live
   records per partition. Use exact integer arithmetic. For raw
   controls exhaust short cases and test selected longer ones
   under 100 million raw guard ticks. Register public experiments
   separately before launching them. Keep all attempts local in
   fresh directories.

## Can one pass replace five?

One candidate uses three complete tours, one for
A, one for B, one for either. Its per-position cost is
330 symbols and its first alias is at 233. Try to
remove the repetition. A released input (all ones)
acts by advancing the phase. Five such symbols
always pay C=2, E=1. Define the two functions V on
phases by summing the first r single-symbol charges
starting at phase zero, multiplying by five and
subtracting r times (2,1). The all-ones program has
the invariant

    5 × fee + V(input) − V(output) = length × (2,1).

Search single fixed words on a hit that also have
a constant adjusted charge across the five starts.
Check if a rotation is forced. Compare matching the
phase advance of the released case and allowing
another rotation. Meet at an interior cut on the
ordered panel and the four pairs of differences of
the adjusted charges. First try up to 56 symbols,
stream one side if necessary under the same record
cap. Include a negative control when a shift breaks
the naive additive rule for observable charges.

## First candidates

Let X and Y be the number of positions where A and B
are present and Z the number with either role present.
For fixed g, the four bins are

    (X+Y−Z, Z−X, Z−Y, g−Z).

Subtract the cost of an empty batch of the same length.
The two adjusted charges are integer linear combinations
of X, Y and Z. For two independent equations take the
cross product of the coefficient rows, divide out the
common factor and apply the displayed change of variables
at g=0. Call the resulting primitive integer relation v.
Then **the first possible ambiguity is the sum of the
positive entries of v**. Its positive and negative parts
give two histograms at that size. Every integer difference
between indistinguishable histograms is a multiple of v.
A nonzero multiple needs at least that many positions.

Raw checks of the four words at the five starts give
the following candidates. Charges shown are five times
the actual fees plus the starting potential minus the
ending one. Keep g fixed and account for any headers
separately. All use the same five physical phases
of the crossed guards.

| Symbols per position | A | B | Either | First alias | Phase |
|---:|---|---|---|---:|---|
| 330 | (80,45) | (65,10) | (60,35) | 233 | Identity |
| 307 | (80,45) | (65,10) | (40,25) | 211 | Fixed rotation by two |
| 209 | (44,27) | (25,5) | (55,30) | 310 | Depends on supply |

The 307-symbol program should recover the incoming phase
by subtracting 2g modulo five from the phase at the end.
Thus the scan can be placed after another computation
with known bills but an unknown result. In the
209-symbol case, use a **known** input phase because
the final phase is part of the answer. These are
candidates for further checks, with no claim of
global optimality. The remaining questions include
the decoder, how to push the boundary, how to
preserve the register more economically, and
public-pin and closure tests.

## Two comparisons without a phase register

A histogram at size g has (g+1)(g+2)(g+3)/6 possible
values. Two timestamps at ticks zero through T have at
most (T+1)² values. Thus even a protocol using arbitrary
hardware and all the input bits for free, with only those
two final observations and a fixed time origin, must take
time of order at least g to the power 3/2. Recovering an
independent phase as well multiplies the number of required
results by five.

To seek a matching construction, compare two further cases.
Register both before testing them.

1. With [two wires and two pools](collective-overlap.md)
   use the *width of a release* to account for many
   votes per transmitted bit. Estimate the gain in
   host service. Charge the extra timing assumptions.
2. Keep a single wide open-drain line. Use four-clock TX
   symbols with three conditional low clocks and a released
   boundary. Two guards test the same wire for low. Give
   one stride four, the other stride eight. Try resetting
   the latter once per position with at least one final
   blank. Then C counts all low symbols and E counts
   half the length of every run of lows rounded up.
   Try a pattern of 2n symbols per position, with the
   following masks to sink the line. Let U mean either role.

       (U A) repeated n−2 times, then U U B blank

   The pair (C−E, 2E−C) should count pairs and odd runs.
   Predict (n−1,1), (1,n−1), (n−1,0), (0,0) for the
   four respective answers. Test an alias at n²−n−1.
   Seek an upper bound using the triangle containing
   all possible pairs. Compare lengths and estimates
   of the best feasible g with the two-wire design.
   Charge clock and readout overhead separately.

Keep the arithmetic and host checks of the latter case in
the budget already specified in this study. Any public-pin
tests of this case need separate registration. Start with
the mathematical models. For the phase-preserving design
also seek a general construction using coprime weights
rather than a search targeting only one START length.

### Follow the geometry of a single line

The [next prediction](collective-one-wire.md) changes
one internal mask in the even-width schedule and
considers odd widths too. Try proving an arithmetic
penalty on attainable areas in the price triangle.
The earlier 2n schedule remains a control.
