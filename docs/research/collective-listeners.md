# What should a listener be able to ask?

Start from [assignment](collective-assignment.md)
at `eef9b00d`. Here are two very different
effects to isolate. Keep the guards, comparison
slots, private port count, local TX bit count
and all renewal markers fixed. The selected key
layout and the interpretation of the two dates
are part of a program. Charge for both.

## First active position

The first-high listener reaches an initial
segment of every row. Sort the rows by the
winning level. The live cells form a staircase.
A binary choice of which cells to drive reads
the area of their intersection with that
staircase. Expect a valuation on the lattice
of staircases under coordinatewise min and max.
Try to characterize the integer and parity
readouts. The first column is compulsory
for every row, with a free *choice* of mark.
Only the sum of those choices should matter.

[Marigo on valuations](https://arxiv.org/pdf/1309.2685#page=1)
studies assigning weights so that downsets
enumerate a whole interval. Our available
weights are normally only zero and one. Ask
which information remains and which could be
recovered by multiple listeners. Distinguish
the full abstract family of staircases from
the cases representable by a given key width.
Allow distinct suffixes for repeated levels.

## First *chosen* active position

Why pay on the first high at all? Let the
listener choose which B votes can mute it.
One more field in the authoring language
should suffice. The TX already carries this
permission on the late drop contact.
No change to either guard. Predict:

1. The same public and per-supplier results
   hold. A different listener may still use
   every high exactly as in assignment.
2. The listener reaches each offer up to
   and including the first high chosen by the
   local test mask. One relay hit at a final
   probe therefore tests **disjointness**
   of the selected positions and the winning
   word before that position.
3. With one high position per service level,
   a different private subset of levels can
   be counted at each rank. The probe can
   be the first bit of an ID suffix. Omit a
   drive on one listener, with no effect on
   another. Specify the handling of exhaustion.
4. Try to prove a minimum width for an exact
   zero-or-one **relay charge**, first with
   arbitrary per-label codes and a free choice
   of every mask. Allow several offers. Repeat
   with the low bit of the charge or a
   complemented answer. A bound for literal
   charges alone might have a short escape.

Keep the same setup and proof budget as the
[assignment plan](collective-assignment.md#limits).
Extend the existing Lean program and verify that
its earlier users retain their claims. Use the
existing digital pilots after the replay queue.
No physical timing claim.

## A sharp difference between answers

Let d be the number of comparison positions.
Choose the label-to-word code once. A listener
sees only the first high among an arbitrary
private subset. It can independently drive on
any subset of the positions it reaches. The
test at a position is too late to suppress
the drive at that same position.

For n ≥ 2 labels and a fresh choice of *every*
Boolean question, these are exact minimum widths
in that interface. Allow arbitrary binary labels,
test patterns and drive patterns in the bounds.

| What the port must return on one row | Positions |
| --- | ---: |
| A literal 0 or 1 added to its relay count | n+1 |
| Low bit of the charge | n |
| A zero or one with optional inversion | n |
| Arbitrary decoder of the relay charge | n |
| Arbitrary decoder of the selected arrival time | n−1 |

Proofs and constructions:

* [First arrival](../../Pinwheel/Collective/ListenDecision.lean).
  Hitting the first test forces a common
  answer on that whole column. Pick a label
  there. To impose any labeling on the others,
  color the chosen label opposite to a second
  label in the column, if one exists. This
  disables the first test or makes it
  irrelevant on the remaining labels. Induct.
  Without positions only a constant is possible.
  With n−1 positions, give each of n−1 labels
  a distinct high and let the remaining label
  use the timeout. This assumes a known row.
  A blank and the timeout label coincide.
* [Relay](../../Pinwheel/Collective/ListenRelay.lean).
  No map of that count can see a high in the
  final position. The upper bound on the number
  of labels drops by one. Use one high per label
  and [drive on changes](../../Pinwheel/Collective/ListenParity.lean)
  of the truth table. The parity through the
  current position is the answer. Or use the
  last position for a probe and choose the
  polarity so its own label is accepted by
  default. The latter gives a complemented
  count for an entire packet only if that
  polarity is common across rows.
* [Exact unit charge](../../Pinwheel/Collective/ListenLiteral.lean).
  Request a zero at a single label and ones
  everywhere else. That one label must have
  hit a test before the first drive, at a
  position where every other label has a zero.
  Thus every label needs its own column
  **before** the end, even allowing multiple
  drives. The [matching code](../../Pinwheel/Collective/ListenBasis.lean)
  uses one high per label, tests the rejected
  labels and drives only in the final position.
  Its value there can be anything. It can
  double as a suffix bit. A missing label
  passes this negative test, so for a count
  of *positive* events it is often better to
  select those events for suppression and
  subtract from the number of rows.

This gives a reason to treat a charge and a
date as different programming interfaces.
The literal charge adds correctly across any
series of rows. A nonlinear decoder of a sum
cannot generally apply its rule separately to
each row. These are single-listener bounds, not
limits on external processing.

### What reaches a date?

A [Pulse](../../Pinwheel/Collective/AssignmentContact.lean)
now has a test field. The assignment compiler
sets it on every bit. The earlier direct
[balance law](../../Pinwheel/Collective/AssignmentRounds.lean)
requires this field at the port in question.
Other ports can use selective tests.

[Listen.physical](../../Pinwheel/Collective/ListenInvoice.lean)
takes the standard sampled contacts.
Per listener, take each winning word or an
all-zero word after exhaustion. In the
[local bill](../../Pinwheel/Collective/ListenWord.lean),
start counting at 1. Reach the first selected
high inclusively, or d+1 if there is none.
This adds to the unspent detector count. The
number of chosen drives reached adds to relay
hits. Sum each measure and add one at the
load. Sorted public results, the count policy
and valid original participant claims survive.
[Listen.build](../../Pinwheel/Collective/ListenCompiler.lean)
compiles per-port tests and offers into aligned
pulses. Check widths for literal claims. Short
lists are extended with false by that compiler.
Builds `assignment-proof-13..19` and
`listen-proof-01..08`.

## Exactly the functions of a direct listener

Fix k rows with levels in 1 through d, sorted
in nondecreasing order. Assume d ≥ 1. A
[panel](../../Pinwheel/Collective/ValuationShape.lean)
is a binary k by d mask. On input x ask for
each row's count through position x[j],
then add. The load has already been subtracted.
This is [evaluate](../../Pinwheel/Collective/AssignmentRounds.lean)
from the assignment interface.

A function F on this domain is computable as
the **integer** charge if and only if all three
tests pass.

1. For every pair of inputs, the sum of their
   answers equals the sum of the answers on
   their pointwise minimum and maximum.
2. In turn, vary only row j from 1 to d. Hold
   all earlier rows at 1 and all later rows at
   d. Each increment of F must be 0 or 1.
3. The value at all ones is between 0 and k.

For the **parity** of the charge with k positive,
test 1 using XOR is the entire criterion.
[Valuation.integerTest and parityTest](../../Pinwheel/Collective/ValuationParity.lean)
are corollaries of [one theorem](../../Pinwheel/Collective/ValuationLimit.lean)
for an additive price of a hit, assuming
commutativity and cancellation. A decoder
looking at more than that price is a different
problem.

### Why only k short chains?

The sum law is necessary because min and max
simply reorder the two entries in a row.
[Closure](../../Pinwheel/Collective/ValuationClosure.lean)
keeps those two shapes in the domain.
On each chain of test 2 we are reading the
corresponding bits of the mask, one at a time.

For the converse, with x = (a, tail), take its
minimum and maximum with (1, d, …, d). The
minimum is (1, tail) and the maximum (a, d, …, d).
So the difference for the first row is independent
of the tail. [Restrict to the minimum](../../Pinwheel/Collective/ValuationGauge.lean)
and repeat. [Put the differences](../../Pinwheel/Collective/ValuationChain.lean)
into columns 2 through d. Split the initial cost
between the k first positions however desired.
[Valuation.synthesis](../../Pinwheel/Collective/ValuationSynthesis.lean)
proves this works, including k = 0. For parity,
an arbitrary bit change needs at most one hit.
Local builds `valuation-proof-01..07`.

For positive k the resulting numbers of different
functions are (k+1)·2^(k(d−1)) for an integer and
2^(1+k(d−1)) for parity. These counts follow by
choosing the initial value and the separately
observable increments. They apply on the full
staircase domain. To realize that domain in a
sort, allow enough independent ID suffixes for
k units in **every** tier. Never drive the
additional columns. Missing supply and the last
level both reach every drive, so this observation
alone need not distinguish them. A sorted
sequence with a shorter key budget may omit
some of the tests.

## Can the other questions keep running?

`standing-masks-01` at `6c51d11e` checked
the 4,680 triples of test, drive and label
through four bits, and 98 one-hot questions
with parity decoding. In the three-row
[simultaneous trial](../../scripts/collective/standing_cases.py)
the winning levels are 1, 3 and 5. One
listener asks for 2, 2 and 4. Changing just
the middle request to 3 changes its shortage,
excess and mismatch from (2,1,3) to (1,1,2).
Instead leave the plan fixed and admit that
middle grade to the count. The count changes
from one to two.

`standing-pulses-01` gives exactly the
same full wire in all three runs, through
drain, with one different pair of local dates
each time. The disabled provider holds the
last drain pulse fixed. This does not show
privacy from the local controller or guarantee
the same drain on another roster.

`standing-shifts-01` predicts a particularly
important failure. Delay Y by two fast clocks.
The RX sample comes at tick 367 with value
one, **both correct**. All eight pairs of
dates change. With a delay of one, six pairs
change and RX is zero at 355. Instead delay
X by two, and the dates are correct but RX
is zero at 372. Include all three in the
[connected test](collective-standings.md#first-pin-budget)
and retain them even if the output alone
would pass. Include X, marker and table lags
of one together as a positive control.

The [joined Lean pilot](collective-standings.md#connected-pilots-and-replay-decision)
preserves the complete wire through the two
one-bit listener edits. The unshifted trio
samples one at 717. The three outside controls
give zero at 722, zero at 705 and one at
717 respectively for (Y,X) delays (0,2),
(1,0) and (2,0). The last still changes all
eight private pairs. Keep these controls for
both digital cuts.
