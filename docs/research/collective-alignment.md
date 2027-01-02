# Can the wait instruction run a row of dynamic programming?

## Experiment

On `codex/collective-protocols` at `9d05f181`, try to make
a chain of ordinary guarded streams into a processor for
ordered matches. A worker has only its phase, samples of
a private or shared data pin and the preceding worker's
release signal. One reader at the bottom should see the
increments of the optimum. No host computes any intermediate
score. No host chooses commands from incoming results.

Take a binary matrix B. Count the largest set of ones with
strictly increasing row and column indices. For string inputs,
B(i,j) can be equality between the two corresponding letters.
This gives the length of a longest common subsequence (LCS).
In applications with private rows B can describe which jobs
each worker can accept, with the constraint that chosen pairs
stay in order. Check the optimum for every prefix. Compare
with direct enumeration and ordinary dynamic programming.

Let A be the optimum for the rectangle strictly above and to
the left of a cell. Let l and d be the increases for including
its row alone and its column alone. Each is zero or one. A
matching through the new corner can append that corner to the
smaller rectangle. A matching avoiding the corner omits its
row or its column, since a pair on each would cross. Hence
the new optimum is A+max(l,d,b), for b the entry.

Write a=1−l. Incoming a is the state on the worker, incoming
d arrives from above. The new state and the signal for below
are respectively

```text
a' = d OR (a AND NOT b)
u  = a AND (d OR b).
```

A row begins with a=1, a column with d=0. Equivalently b
chooses the exchange (d,a) or the comparator (a OR d,a AND d).
This is also a useful independent test of a circuit language.
Every row must output the right **timed** signal to feed a
copy of itself, with one bit of state carried over to the
next cell. Independent truth tables would not suffice.

## Proposed search and cost comparison

Let a stream have stride p, release width g and phases q from
0 through p−1. Use [the pulse model](collective-feedback.md#the-two-drives-and-the-extra-two-clocks)
for a guarded word with low duration g−1 and high duration
p−g−1. At raw sample t the state decrements towards zero or,
if ready and matched, goes to p−1. The pin is released two
ticks later exactly for 1≤q≤g up to the terminal case. Take
p≥4 and 2≤g≤p−2. Start with two distinct phases representing
a. The match at each tick is a conjunction of an allowed
local function of b and a sample of the preceding pin.
Try both senses. For a fixed row skew require downstream
samples to agree on every use of u. Allow slots without a
test. Try requiring a constant number of successful samples,
then price any variable reserves and drain time explicitly.

Test raw constructions against the actual pin convention and
TX boundaries. Include the first and last events, sending
new data without changing programs, the observed RX return,
clock and wire offsets, accidental hangs or incorrect answers
despite accepted commands. Compare the physical stream length,
frame duration, boot, number of devices, feeds and returned
data with sending the matrix, broadcasting the two strings and
the arithmetic work of a conventional controller. A linear
array uses parallel hardware. A time result will not imply an
information lower bound against a centralized string algorithm.

Use the [local limits](collective-protocols.md#initial-allocation),
one main search at a time with at most two million live states
per partition. Start with small p and explicit finite actions.
If a single uniform worker fails, test complementary encodings,
a larger phase alphabet, offsets across cells or a second
worker. Seek a mathematical explanation for any obstructions.
For pin testing begin with the simultaneous source model and
new local attempts. Set the expected examples, timing and
comparison budget here before a selected RTL and frozen
functional gate replay. No chip change or physical run.

### Context

The grid has a direct precedent. [Krusche and Tiskin, section 3](https://arxiv.org/pdf/0903.3579#page=6)
describe string comparison using adjacent comparators at
mismatches. In wire coordinates a straight wire at a match
takes the horizontal bit down and the vertical bit to the
right. More generally [Madhavan, Sherwood and Strukov](https://sites.cs.ucsb.edu/~sherwood/pubs/ISCA-14-racelogic.pdf#page=5)
use timing to implement dynamic programs, including sequence
alignment. The question here is how much of the grid fits a
**fixed sampled wait** with stream rearming and ordinary pin
links. No historical priority or performance advantage over
purpose-built hardware is assumed.

### What the closure test requires

For each of the eight triples b,d,a, follow its phase over a
frame. Choose the same local waveform for all triples with
a given b. At every potentially active tick choose the sense
expected on the preceding pin for incoming d=0 and d=1.
If workers start Δ+2 clocks apart, the pin level in question
is set by the preceding worker's phase Δ ticks later in its
own frame. Check this level against **all** preceding triples
producing u=d. Impose no constraint if the local guard could
not be listening in any of the affected cases. Require all
eight final phases to encode a′. First look for a worker
needing no pin value outside the preceding frame.

## One bit crosses each boundary

[The grid proof](../../Pinwheel/Collective/Alignment.lean)
represents a matching by successively appending pairs at
strictly larger coordinates. It checks the recurrence against
both a witness and an upper bound on *every* such matching.
`Alignment.correct` identifies the largest size for every
prefix of a binary matrix, with no assumption on how the
matrix was supplied. [Words](../../Pinwheel/Collective/AlignmentWords.lean)
specializes to equality over any alphabet with decidable
equality. `Alignment.lcs` proves attainment and optimality
using Lean's `List.Sublist`.

There are two readout possibilities. At the bottom count all
u=1 outputs. At the right edge count all rows ending with
a′=0. They agree because a′+u=a+d at each cell, a starts
at one and d starts at zero. The proof gives both readings.
They return the length. Recovering a sequence that attains
the optimum would require additional information or work.

These theorems are about the Boolean grid. A timing
implementation has to preserve the signal contract as well
as the eight rows of the truth table.

## Strengthen the test

The first search requires a uniform preceding signal on
all active slots, even for workers busy at that offset,
and no tail crossing. Try a larger class in which a level
is required only when the guard could actually match. Allow
reading the beginning of the following frame as long as its
value is guaranteed for every next cell. Bound each search
by fixed stride, output width, skew and duration. Use the
CaDiCaL binary included with Lean to find assignments, verify
every returned clause and independently replay all eight
transitions and their link conditions. Keep timeouts and
search caps distinct from negative results. A small exhaustive
lower bound would be of interest but an unchecked solver
failure alone grants none.

There is a structural bottleneck. In the exchange case the
worker must forget the old a but publish it, and remember d
but avoid publishing it in place of a. Consider the last
tick on which the two incoming data patterns for d differ.
Assume its output tap is later within the frame and separates
the two possible output bits. The four exchange trajectories
must be at **four distinct phases at that tap**. Different a
requires different output levels. Different d requires distinct
phases because the remaining tests are identical and the final
states differ. Each output level must accommodate two phases.
See if these minimal capacities are attainable.

### Checked signal interface

* [Clock](../../Pinwheel/Collective/AlignmentClock.lean)
  defines the timings and the cross-row compatibility check.
  A worker may use a different data waveform for each b.
  It tests both pins. For an incoming d, the expected level
  matters only at offsets where there could be a test.
  `Trimmed` asks that the two nominal d levels agree whenever
  one is irrelevant. Enforcing it just copies the used value
  onto the unused case. It is needed for the following bounds.
* At a nominal contrast the upstream output must separate the
  two possible answers at that tap. It cannot be in a future
  arbitrary frame. [Skew](../../Pinwheel/Collective/AlignmentSkew.lean)
  proves Δ≥p−g for a worker feeding a copy of itself. Before the
  first contrast the histories agree. Even after different hits
  the release pin cannot show the difference any earlier. With
  two sampler clocks the physical skew is at least p−g+2.
  The verified `Fits.four` argument above then applies to
  the last contrast.
* [Line](../../Pinwheel/Collective/AlignmentLine.lean) composes
  the local checks across time, including samples of the next
  frame. [Rows](../../Pinwheel/Collective/AlignmentRows.lean)
  composes any compatible array and gives the optimum on both
  borders. A bottom output needs a valid tap. A final-state
  reading needs distinct phases at each row boundary.

This is a conditional theorem about the phase and link
recurrences. It assumes enough hits, the specified input levels
and exact skew. It does not yet supply any choice of stride,
word, launch, halt or physical readout.

## Two streams per row on the unchanged guard

The isolated search found a worker at stride and span four
with initial phases 3 and 0, but the emitted level could be
read at just one internal tick. Its own input would require
a usable answer twice, three ticks apart. Add a **relay**
guard. Let one pulse become permission over a longer interval.
Try this construction at `bc708445` before seeking smaller ones.

Give a row a regular duplex transmitter and two identical
non-transmitting guards. Use one period of eight raw ticks
per entry, including the inter-cell boundary. Each guard has
low duration five, high duration one, requires both inputs
high and sinks output 0 in WAIT and HIGH. The first guard W
receives X and V from above (use a pull-up at the top). A
relay R receives the output G of W and a strobe C. The relay
produces the V of this row. All ties use passive highs.

* Column j of row i starts at T=340+8(i+j) from the simultaneous
  session origin, zero based. W is first eligible at column
  zero's T. R is first eligible at T+4. Initially a=1.
* X releases for b=0, sinks for b=1 and always releases at
  tick 5. The data body starts two ticks before T. Use TX
  low duration six, high one, enable mode. Release the second
  pin C only during high, at tick 4. Wait for d=0 via V from
  above, high at ticks 0 through 5 and low otherwise. For
  d=1 it should stay low throughout.
* Encode a=1 by immediate eligibility and a=0 by eligibility
  at tick 5. A worker should hit at tick zero when d=0, a=1
  and b=0. Otherwise it should hit at 5 when d=0, and have no
  hit when d=1. For d=1 the next phase is zero. For d=0 the
  phase follows from the match location. X may already carry
  the next bit at ticks 6,7. V must block it for d=1.
* Predict G at 4 equals NOT u. The relay should hit at 4
  exactly for u=0. Its release at ticks 8 through 13 is the
  required V signal in the following row. Try sampling this
  same V with RX on the **original** transmitter. Tick 1 of
  the next column should recover NOT u.
* Send n private bits and one trailing mismatch. Give W and
  R n+1 matches. The trailing mismatch should rearm both
  devices on a regular eight-clock rhythm. All idle pins then
  release. Try to show they can run to completion without any
  further symbols, including with neighbors already finished.

Let L be the optimum through this row and P the optimum above,
in the first n columns. Predict the two relative BUSY falls
from the row's first T,

```text
W    8(n+P) + 4 + 5(L−P)
R    8(n+L+1).
```

This would give **all** prefix scores via normal RX and the
last score in a single timestamp. Test exact pin intervals,
all event counts and drain behavior. Include zero and full
input matrices, a greedy counterexample, sequence alignment,
change one entry, raw offset controls, live multi-provider
union per row, fixed programs and repeated transfers longer
than the FIFO. The source pilot stays within two million
chip edges total and the usual one process at a time. Use
fresh tags for any further checks. Treat digital and physical
qualification separately.

### What can the receivers recover?

The three-row pilot reached the predicted BUSY edges and
returned 1101111, 1101011 and 1011010. Investigate what
can be learned **without reading any of the offers**.

Let F(i,j) count the rises returned through j columns after
i rows, with zero margins. At cell (i,j), compare F(i+1,j+1)
to both neighbors F(i+1,j) and F(i,j+1) and to the diagonal
F(i,j). A strict increase over both neighbors forces a one.
Equality to the diagonal forces a zero. Try showing that all
other cells are independently free. Then the rows of
`u AND NOT d` would be the smallest support preserving all
prefix scores at once. Test deleting every free offer in one
operation and backtracing a true optimum using only the
replies. Count how much ambiguity remains. This is an
information question, not a privacy claim. Check the small
cases against brute force including all input matrices up
through 3 by 4.

For multiple suppliers tie their data outputs on X. Connect
only the first transmitter's strobe C to R, and V back to
every transmitter. With no offsets each supplier should
receive the same vector. Charge every chip, stream, wire and
fixed host transaction. Try a one-tick late vertical tap
and a two-tick late return. Require a concrete change to
the observed data or answer in each negative control even
though every request is accepted. Keep the first source
series including the pilot under two million chip edges.

### First source results and pin comparison

The twelve scripts in [alignment_pins.py](../../scripts/collective/alignment_pins.py)
produced 902,616 chip edges in `alignment-source-06`. The
[small exhaustive check](../../test/test_collective_alignment.py)
confirmed the interval prediction. For 3 by 4 there are 110
distinct reports among 4,096 matrices, all with exactly
the indicated set of preimages. At each cell conserve the
sum of a and d in the two outputs. Only (a,d)=(1,0)
depends on b. In that case u=b. In particular a forced one
is exactly u AND NOT d. This gives a local legality check
and a pruning rule. For the last available rise, either it
is also a rise in the previous row, or the corner is forced.
In the former case pass the column up unchanged. In the
latter take the match and pass the preceding column up.
Iterating gives a real witness with just a reverse scan of
the received bits. This takes at most m+n scan steps after
validating and indexing the m rows.

Use the same three suites for RTL and the existing guard-03
functional gates. Budget one million chip edges per model,
one runner and up to four simulator processes as before.
Repeat all 12 simultaneous Lean traces and require exact
identity, wire resolution, host receipts and pin intervals.
Check the ordinary dynamic program, every pulse location and
timestamp, and the backtrace. Include the two 6 by 6 cases,
predicted optima five then six on changing one offer. The
string example should keep length seven on pruning. Expect
the 12 by 127 fixture to beat each of its three supplier
lanes alone. Check a 2,049-bit duplex transfer on each of
eight rows. Also require the wrong answers observed on the
delayed wires, with an additional report-only check using
both BUSY times. In particular a false one on a 1 by 1
matrix is itself a perfectly legal reply. No claim about
detecting all faults, physical timing or a board run.

## From two Ready engines to a rectangular processor

The single-guard searches were inconclusive. They gave a useful
four-clock truth table when the output did not have to feed
an identical copy, and the skew bound above. Adding a relay
gives a constructive solution with the existing instruction
set. No new controller or opcode is required.

* [Cell](../../Pinwheel/Collective/AlignmentCell.lean)
  checks both the isolated phase machine and the operation
  on a Ready execution with at least two credits. The second
  contact can be at ℓ=4 or 5. The data test can be high or
  low. The input from above must be high at both contacts
  and between them for d=0, and low throughout for d=1.
  For a=1 the phase is zero. For a=0 it is ℓ. The output
  at tick four is the complement of u. The state at tick
  eight has the required next phase. A credit is consumed
  exactly when d=0.
* [Relay](../../Pinwheel/Collective/AlignmentRelay.lean)
  proves the second guard either hits at the strobe or
  waits all eight ticks. This restores the exact six high
  ticks or eight low ticks on the next row. Both raw inputs
  are specified with their actual two-bit packing.
* [Tail](../../Pinwheel/Collective/AlignmentTail.lean) and
  [Stage](../../Pinwheel/Collective/AlignmentStage.lean)
  account for every remaining credit. After j columns out
  of n the worker has n−j+1 plus the input rises, the relay
  n−j+1 plus the output rises. Once the offers end, only
  the scheduled contacts need to be high on the input from
  above. A guard finishing earlier stays released from
  its fetch through completion and release until another
  start. This suffices to induct across both data and tail.
* [Array](../../Pinwheel/Collective/AlignmentArray.lean)
  proves `Circuit.optimum`, `Circuit.stops` and
  `Circuit.answer`. Any finite array meeting the contracts
  computes the maximum on **every prefix**. Row i, starting
  at zero, needs only i+2 drain contacts including the
  trailing mismatch. In positive polarity idle supplies the
  surplus for free. Both BUSY edges above follow, substituting
  ℓ for five. The bottom relay completes at
  T₀+8(m+n+L) for m rows and optimum L≤m.

The hypotheses are accepted starts six clocks before the
first eligible test on each guard, the installed guarded and
halt words, released idle, no restart, the aggregate offer and
strobe windows and synchronous wired inputs. The theorem
applies to the actual Ready step recurrence under these
conditions. It counts the observed BUSY falling edge at the
clock before the state first seen completed in the replay.
It does not turn raw guard inputs into proof of the TX
script, physical voltage levels or a guarantee against skew.

## Supplying the matrix and checking each answer

[Source](../../Pinwheel/Collective/AlignmentSource.lean) checks
the three image encodings and the TX waveform, including the
body, boundary, receive sampler and idle. [Port](../../Pinwheel/Collective/AlignmentPort.lean)
uses `Span.duplex` to obtain these from a fresh stream with
accepted prefixes, enough receive space on each reservation,
a halt and no restart. Reserve the first bit three clocks
before the first worker test. Encode NOT b, then one final
one. Each provider drives a copy of b. The shared data wire
is high until **any** supplier offers a match. The first
provider supplies the strobe.

[Suppliers](../../Pinwheel/Collective/AlignmentSuppliers.lean)
connects any nonempty number of such providers per row,
including different numbers in different rows.
`Network.solution` gives the optimum of every corresponding
prefix from **each** provider's receive history. It permits
zero or one tick of arbitrary return delay. `Network.circuit`
gives both completion times. The statements reach the
logical bit ledger at each capture. They assume the supply,
RX space, launch and pin connection conditions. They leave
physical edges and the transport of the received chunks
to the separate checks.

### Digital result

At `68eab567` all twelve `alignment-01` cases agreed between
the simultaneous source, RTL and the functional gate model.
Times are raw clocks since the runtime origin, except for
the last column which includes the 736-clock parallel
installation and all host transactions. Each chip has an
independent host port.

| Example | Matrix | Chips | Optimum | Last relay falls | Host packets | Cold to release |
|---|---|---:|---:|---:|---:|---:|
| First row has only the last column | 6 × 6 | 18 | 5 | 476 | 108 | 2,010 |
| Add one early offer | 6 × 6 | 18 | 6 | 484 | 108 | 2,010 |
| PINWHEEL and TWINWHEELS | 8 × 10 | 24 | 7 | 540 | 144 | 2,026 |
| Six suppliers in three groups | 3 × 6 | 12 | 3 | 436 | 78 | 1,986 |
| Three lanes, one-clock return lag | 12 × 127 | 60 | 12 | 1,548 | 516 | 2,850 |
| Continuous duplex | 8 × 2,048 | 24 | 8 | 16,852 | 656 | 18,426 |

A greedy algorithm taking the first available match scores
one on the first example. The third returns INWHEEL on the
original and the pruned mask. Pruning drops two of ten
matches, preserving every prefix. In the three-lane fixture
each supplier lane alone can match at most four rows.
These costs buy concurrent processing of the arbitrary input
matrix and return paths. A serial controller with the strings
can often do much better than building the whole matrix.
The [binary streaming test](collective-serial-alignment.md)
asks whether one transmitter can suffice.

Three controls kept all host responses valid. One extra
clock to the second worker made an empty 2 by 2 matrix
report rises 00 then 11. Two extra clocks to all receivers
made a crossed pair report 11 twice. Both reports are
impossible for any matrix. A late response from a single
empty cell looked like a legal match but disagreed with
the BUSY edges. The combined check rejected all three.
This is a narrow test of detectability. A different but
self-consistent set of offers can pass both checks.
