# One wire and the missing prime

Start with the [single-line test](collective-histogram.md#two-comparisons-without-a-phase-register).
Does the arithmetic of the *length of one cell* determine
how much a network can learn about its input?

Give each member either role A or role B and one private
bit per item. A role is present if at least one of its
members is active. Complement the bits to count
unavailability. A host expands its bits locally. Each
calendar position has W four-clock TX symbols, ending
in a guaranteed blank. For each preceding symbol choose
a fixed mask A, B, U (either) or blank. A true mask sinks
a common line for three clocks, then releases it for one.
Wait repeatedly on low level with guards of strides four
and eight, eligible at the first symbol. No crossed feedback,
extra register, local count or previous-position dependence.
A protocol in this class is successful when the two bills
and public g alone determine all four bins.

## Conjecture before running

For n ≥ 3 predict the following exact laws. Let d be
the smallest integer ≥ 2 coprime to n, equivalently
the least prime that does not divide n.

| Full width W | Success possible exactly for |
| --- | --- |
| 2n | g < n(n−1) |
| 2n+1 | g < n²−d |

The longer case can gain a whole row of the triangle,
with an arithmetic penalty. Test against all represented
guard costs, including choices not found by any search.
The prediction at n=32 is a first alias at 1,021.
This should fit **1,008** full positions in 65,520 TX
symbols with both credits below 65,536. For widths ≥66
the TX bound alone limits the input to 992. For smaller
widths test a converse, including both parities.

### Proposed programs

Let C,E count the stride-four and stride-eight matches.
In each run of l active symbols expect l and ceil(l/2).
Put X = C−E and Y = E. X counts disjoint adjacent
pairs and Y counts the maximum number of nonadjacent
active symbols. Thus 0 ≤ X ≤ Y ≤ n. Use the older
bin order both, B, A, neither with **presence** as yes.

* W=2n. Number the 2n−1 data symbols from zero.
  Ask for B on even positions and A on odd positions.
  Replace the mask at index two by U. Expect
  X = (n−1,0,1,0) and Y = (n,n,n−1,0).
  Then A alone is known modulo both n and n−1.
  This would improve the first predicted alias in
  the original plan by one.
* W=2n+1. Number the 2n data symbols from zero.
  Ask for A on every even index. Keep the first odd
  index A, make the next d−1 odd indices U and
  the remainder B. Expect X = (n,0,d,0) and
  Y = (n,n−1,n,0). The key cancellation is

      nY − X = n(n−1)(h+b) + (n²−d)a

  where h,b,a denote the counts of both, B alone
  and A alone. Seek a direct modular decoder.

### Approach to a converse

Represent a price as three nonnegative integers
(X,Y−X,n−Y) with sum n. Consider the four signed
double areas in the [additive criterion](collective-overlap.md#the-general-square).
Their positive mass is either an absolute area
or the absolute determinant of **two disjoint
differences**. Expect a bound of n(n−1) unless
two differences traverse the full length n along
two different coordinates. Then each joins a corner
to the opposite side. The remaining determinant
should be n²−rs for two integer distances r,s.
If a distance shares a factor with n, or both are
one, look for a common factor of the minors.
This predicts the d penalty for *any* four
integer points in the triangle.

The narrower width prohibits the corner X=n.
The other two corners would require a blank
and a perfect alternating mask. Test whether
interleaving a second mask in that alternating
one forces a degeneracy, using the identities
for pairs and nonadjacent symbols. Preserve any
counterexample and adjust the statements before
testing on pins.

### Evidence and resources

Use the [existing study allocation](collective-histogram.md).
Include charging, reset, both stop dates, scheduling,
possible stalls and number of **expanded TX bits**
in a comparison with the two-wire and crossed guards.
Until a public experiment
is separately registered, seek mathematical proofs,
raw guard tests and small exhaustive controls only.
The source and netlist of the device stay fixed.

## The triangle is sharp

[Least.triangle](../../Pinwheel/Collective/TallyTriangle.lean)
proves the full odd-width *numerical* prediction.
For **every** n ≥ 3 and every g ≥ 0,

    ∃ four integer prices (x,y) with x,y ≥ 0 and x+y ≤ n
        that distinguish every histogram of size g
    ↔ g < n² − d.

Allow the designer to pick all four prices independently.
For the candidate bills take x = X and y = n−Y.
Both this reflection and replacing X by C = X+Y
preserve equality of bills at a known total.
[Least](../../Pinwheel/Collective/TallyLeast.lean)
exists, is prime, misses n and proves every smaller
prime divides n. For the modular inverse in
[longRead](../../Pinwheel/Collective/TallyRead.lean)
one also needs n−d coprime to n−1. Any common divisor
≥ 2 would be coprime to n and divide d−1.

Here is the obstruction.

1. A table that succeeds at g ≥ n(n−1) needs a nonzero
   [primitive cofactor vector](../../Pinwheel/Collective/TallyPrimitive.lean).
   Its positive mass is at most n². Dividing by even two
   would give a collision. A separate argument handles rank loss.
2. In barycentric coordinates (x,y,n−x−y), if every
   coordinate difference of an edge is below n in magnitude,
   its [determinant](../../Pinwheel/Collective/TallyEdges.lean)
   against any other edge has magnitude at most n(n−1).
   Three prices with no short edge must all be corners,
   forcing divisibility by n of the four signed areas.
   This [bounds each area](../../Pinwheel/Collective/TallyFaces.lean).
3. For [disjoint edges](../../Pinwheel/Collective/TallyDisjoint.lean)
   spanning n along the same coordinate, n divides every
   price in that coordinate. Otherwise orient the two
   axes to give (n,0) to (0,r) and (0,n) to (s,0).
   The determinant is n²−rs. Each distance is positive
   and coprime to n by primitivity. If both equal one,
   the third coordinate is (0,n−1,0,n−1), also impossible.
   Thus [rs ≥ d](../../Pinwheel/Collective/TallyCorner.lean).
4. Positive mass is bounded by the largest absolute singleton
   or pair sum, since all four sum to zero. Pair sums
   are exactly the disjoint determinants up to sign.
   This proves the upper bound. The proposed longer prices
   attain it by a direct decoder. At fixed n all inverses
   can be computed before seeing any input.

This theorem concerns additive prices. It does not assume
a word generator, transmitter implementation or sampling margin.
The connection to masks and the stronger even-width converse
are separate obligations.

## Exact capacity on one sampled wire

The table above holds for all fixed masks in the stated
class. [even, odd, onlyWidth and tx](../../Pinwheel/Collective/TallyCapacity.lean)
apply to the full width **including** the final blank.
[Ticks](../../Pinwheel/Collective/TallyTicks.lean)
proves the prices directly for `Cycle.hits` and
the outgoing phase zero. [exactRaw and rawCapacity](../../Pinwheel/Collective/TallyScan.lean)
lift both directions to the same raw predicate
stream for both observers, with arbitrary slot order.
In particular no fictitious collision entered through
the integer relaxation. Every valid histogram is
realizable by a schedule.

The extra constraint on an even width is worth isolating.
For data length L, write A,B for the Boolean lists
selecting each role, H for their union, R for the positions
of A outside B. The two statistics X,Y are each monotone
under insertion of active symbols into blank positions.
Moreover

    X(H) ≤ X(B) + Y(A) + min(X(A), L+1−2Y(B)).

Indeed C(H) = C(B) + C(R), Y(H) ≥ Y(B),
Y(R) ≤ Y(A) and X(R) ≤ min(X(A),X(complement of B)).
[Splitting on the first run](../../Pinwheel/Collective/TallyRuns.lean)
gives Y(B)−X(B) ≤ 1+Y(complement of B), so
X(complement of B) ≤ L+1−2Y(B).
See the [union proof](../../Pinwheel/Collective/TallyUnion.lean).

For L < 2n, X ≤ n−1. The determinants pairing H
with A or B are then bounded by n(n−1) by monotonicity.
If A and B are a full distance apart in the third
pairing, the inequality and its mirror force X(A)
or X(B) to be zero and the other to equal X(H).
Primitivity forces X(H) ≤ 1. Even the crude bound
2n now suffices. [Even.bound](../../Pinwheel/Collective/TallyEven.lean)
and [narrower](../../Pinwheel/Collective/TallyMasks.lean)
implement these steps. [Both schedules](../../Pinwheel/Collective/TallyPrograms.lean)
attain the predictions, including when n=3.

With a 65,535-symbol transfer limit, widths ≤64
give at most 991 positions and widths ≥66 give
at most 992. Only width 65 can reach 1,008.
It uses 65,520 symbols, 262,080 raw clocks and two
counter reserves of 64,513 and 32,257 including one
extra hit each. These results assume exact sample
alignment and reset. The bound permits no observations
of sender identity, early terminations or further labels.
Raw sampling alone does not establish a TX mapping,
BUSY timing, electrical behavior or qualification.

## Two commands per program

Make each transmitter a two-word stream and halt.
The [sender](../../Pinwheel/Collective/TallySend.lean)
uses enable mode with TX inversion, LOW 1, HIGH 2,
and idle sink on pin 0. The base pins release, so
the output is high impedance in the initial FIFO
stall. A true bit enables the low sink for three
clocks. The fourth clock releases. The *idle*
sink takes over immediately after the last boundary.

The two observers each use a repeating low test on
input 0, LOW 1 and HIGH 1 or 5, and halt. Leave their
output pins unconnected. With K data symbols per
position and g positions set

    L = Kg + 1,    R = floor((K+1)/2) g + 1.
    T = first data date + 4(K+1)g.

When the senders halt, both tests become permanently
true. Record the two BUSY falls on the public clock

    c = T + 4(L−C),    e = T + 8(R−Y).

Invert these equations and run the appropriate decoder
on (C−Y,Y). No sender needs to compute a marginal.
The clocking cost includes the **parallel** drain.
At K=64 the last fall is at most 516g+8 clocks from
the first data date (520,136 clocks for 1,008).

[Board.full](../../Pinwheel/Collective/TallyBoard.lean)
and the two parameterized theorems above it derive
these outputs from sampled-ready engine executions.
Every participant may now contribute either role,
both or neither at each position. The only operation
on the shared line is a simultaneous low by one or
more participants. [Local expansion](../../Pinwheel/Collective/TallyPool.lean)
commutes with this union. [Line](../../Pinwheel/Collective/TallyLine.lean)
derives the observer samples. [Supply](../../Pinwheel/Collective/MeterSupply.lean)
takes accepted START, no earlier TX reservation and service
at every deadline. [Stream](../../Pinwheel/Collective/MeterStream.lean)
tracks the program counter across arbitrary raw traces.

Assume successful image installation, common engine START
and first data date, the per-prefix FIFO conditions, a
nonempty pool, exact resolution of pin 0 at both
observers and no restart of senders during readout.
The price and horizon calculation needs no assumptions
about simultaneous changes being physically safe.
Qualifying those changes is separate. Quad scheduling,
actual image words, RTL and gates still need experiments.

## Pilot plan before simulation

Implement the exact-width encoders, raw predicates and
two-date decoder independently of Lean. On the host
exhaust all masks through W=8. Check prices directly
from traces, test whole histogram layers around the predicted
aliases, and compare with the older even-width construction.
Include arbitrary local H and empty votes. Check the
16-bit lengths and both boundary regimes. Search for
a silent error when just one member delays transmission
by one clock. Keep any such counterexample.

Then try the [public interface](../protocols/streaming-ready.md).

1. Test the four singleton outcomes, both parities and
   a real collision. At n=3 and width seven, predict that
   six A plus one empty and four H plus three B give the
   same bills. Retain both calendars.
2. Try a split panel with at least 16 participants and
   one change in one member. Hold programs, topology,
   counts, packet dates and commands except TX bits fixed.
   Inspect all return bytes and both stops. Separate any
   skew failure from these aligned runs.
3. At g=1,008 use two participants. Compare the histograms
   (77,768,0,163) and (0,0,821,187). These differ by one
   hit in C and none in Y. Predict four clocks of separation
   at the C fall and equality at the other. Include setup,
   TX volume, FIFO scheduling, pin count and readout in a
   comparison to the two-line approach.

Allow up to 8 million chip edges in source-only pilots,
in addition to the earlier recurrence budget. Use one
active run and fresh directories. Select cases for
replay only after checking the independent result and
recording a cost. Retain all earlier failures and limit
claims to the layer actually checked.

### Refined skew prediction

Before the pilot, the charge calculation suggests
a stronger conclusion. [A common tick](collective-blocks.md)
may protect both bills against arbitrary combinations
of zero- and one-clock offsets. Check the existing
strict-grid decoder and a decoder using integer floors.
At two clocks late the signal can cross a symbol boundary.
Look for a silent error there as well.

For a concrete negative control take n=3 and W=7.
Give one sender BAA and a second B--. Delay only
the second. At two clocks of delay each of the
two B pulses should merge into five low clocks.
Predict two extra C hits, no extra Y hits, and
a change from (0,1,2,0) to (2,1,0,0) with dates
(28,16) becoming (20,16), still exactly on grid.
This case tests the semantic effect of a timing
error with the same individual bits.

The general [common tick theorem](collective-blocks.md#the-exact-test)
now holds for any logical stride. Applying it to
staggered TX requires an argument that the actual
line supplies these blocks, and handling the carry
into the final drain.

### A tick of tolerance through the stop dates

[Later.full](../../Pinwheel/Collective/TallyLater.lean)
extends Board.full to **any fixed zero- or one-clock
first-bit delay per sender** under the same service
conditions. The nominal stop equations each acquire
a delay of zero or one. The same decoder with integer
division gives the exact histogram. The last report
is due within 520,137 clocks from the nominal first
data tick. This proof uses the [joint phase and count
readout](collective-blocks.md#the-observer-returns-both-states).
It does not assume that every late edge was seen, or
that all repetitions had identical observed durations.

## Results from the engine

`build/collective/tally-test-01` passed nine host
tests. `tally-source-01` ran all 15 sessions from reset
using the Lean network driver. 4,629,586 chip edges,
trace digest
`78acf9de4172d1040a46682d96a82b0e587e5cc559463dabe225372fa8823aa5`.
[The cases](../../scripts/collective/tally_pins.py)
include both the exact alias and the two-clock error
above. The former gives (52,32) for **both** calendars
and the decoder rejects the population size.
The latter returns exactly the predicted wrong answer
(2,1,0,0), with all replies identical to the successful
zero- and one-tick runs.

* With n=9 and 66 slots the split panel has 16
  participants plus two observers. One member adds
  A just at the last slot. Eleven TX bits change in
  one request at 5,105. The bins go from (17,17,16,16)
  to (18,16,16,16). The two falls go from (7,638,6,650)
  to (7,598,6,642). All 356 runtime replies agree.
  410 host commands including installation. The
  wall is 11,099 clocks including setup.
* With n=32 and 1,008 slots each of two participants
  sends 65,520 bits. The input change flips 52,235
  payload bits in 1,615 requests. **Only four clocks**
  separate the first falls, 405,526 versus 405,530.
  The second fall is 310,298 both times. The readout
  recovers the two extreme histograms above. All 2,056
  runtime replies match. All four images have two
  instructions. Setup 736 clocks. Release at 520,478.
  Wall 521,459 including setup and final replies.

All fall and request dates start after independent
uploads, measured as zero-based ticks on the common
schedule. Both observers use BUSY. A controller must
time those falls. No RX is needed for this measurement.

### Matched baseline before replay

To compare the two designs on **identical inputs**
use the same pair of 1,008-bit A and B records
before expansion. With one participant per role the
one-line presence and the two-line unanimity questions
coincide. Run [the existing short overlap](collective-overlap.md)
at n=23, the smallest fitting short parameter. Its
first alias is 1,057. Expect 181 ticks per slot
instead of 260 and 32 refill requests instead of
2,048. Predicted later falls relative to first data
are 287,449 and 293,149 clocks. Allow 3 million
additional source edges for the matched pair. Keep
the same unilateral checks before selecting replay.
This compares two existing designs. It is not a
claim of optimal time across protocols.

### What the saved wiring costs

The matched source pair passed exactly. Here a tick
is a model clock. Aggregate service sums transaction
lengths across independent host ports. It excludes
gaps and one reset tick per chip. Wall is the maximum
over ports including upload, idle waits and RELEASE.

| Both records are the same 1,008 private bits per role | Single line | Short overlap |
| --- | ---: | ---: |
| Chips | 4 | 4 |
| Data nets + internal marker returns | 1 + 0 | 2 + 2 |
| Instructions across the chips | 8 | 10 |
| Bits uploaded by the two senders | 131,040 | 2,016 |
| EXCHANGE64 requests | 2,048 | 32 |
| Commands including installation | 2,068 | 54 |
| Aggregate service ticks | 512,804 | 13,326 |
| Longest cold boot | 736 | 1,226 |
| Nominal data clocks | 262,080 | 182,448 |
| Both answers known from first data, case 0 | 405,188 | 287,449 |
| Both answers known from first data, case 1 | 405,192 | 293,149 |
| Fixed wall clocks in either case | 521,459 | 373,788 |

Each design uses two senders, one per role.
Each sender and observer has its own host port.
Both designs require measuring two completion dates.
Use 245 ticks per ordinary transaction, 248 per refill.
The dense TX schedule refills after the first packet
every 256 ticks, with eight clocks between transactions
and a four-clock smaller first separation. The short
overlap has 11,584 clocks between regular refill starts.
The short cell wins here on both service and completion.
The single wire allows arbitrary multi-role private
offers and avoids the return-path assumptions. It is
also a way to obtain the same charge resolution with
just two fixed observer strides, four and eight.

### Replay decision

Include the two baseline cases. For all five explicit
suites `tally_small tally_controls tally_panel tally_scale
tally_baseline`, expect 7,616,950 edges and trace
`e2f8df8ce60e7b4a152c4652a3ffbd134cfada828aec9260c4778a21eaafd9ff`.
Allow 7.7 million edges each for RTL and guard-03
functional gates plus the two fresh source generations.
Use the same ordering, resource cap and source field
comparison as the [overlap replay](collective-overlap.md#replay-decision).
Keep the exact alias and silent failure.

### Result on both digital models

`tally-01` ran all 17 cases at clean `c4fce399`.
The trace matched the prediction at both cuts, as
did the 7,616,950 edges per model. Model JSON was
byte-identical (SHA-256
`5484a192e1063a9768d947c6f51066682f1b3932bab8e40aa221f34e69d6afe7`).
All fields matched the pilots `tally-source-01`
and `tally-source-02` except the source-only flag
and replay partitions. This includes the intended
wrong answer. The single-wire advantage is the
simpler connection. The measured service and wall
times favor short overlap in this comparison.
