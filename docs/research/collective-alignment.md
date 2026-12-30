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
