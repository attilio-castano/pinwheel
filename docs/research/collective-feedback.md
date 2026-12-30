# Can feedback exchange two states?

[One guard](collective-cycle.md) cannot swap two phases and leave
a third fixed. What if each of two guards sees the other's output?
Keep each stream instruction and the wiring fixed for the run.
Require both owners to read the answer without changing any host
request in response to it.

## Test and decision

The exploratory search found two candidate rhythms. Two mutually
inhibiting guards at strides 6 and 8 appear to generate all maps
of five states by composition. Strides 6 and 11 with opposite
senses appear to need just 24 TX symbols to select any map.
Use the second pair for the next tests. The first in-memory search
accidentally tested self-feedback. Its negative result has no
bearing on the crossed circuit. Recheck the crossed design with
a separate event simulator and the public-pin tests.

The candidate uses an ideal shared data wire X and individual outputs
U and V. Each guard has an input for X and another for its neighbor.
One waits for X low and V low. The other waits for X low and U high.
Explore both a single selector and two selectors with simultaneous
readback. In the latter case use a 2:1 frequency ratio. Test whether
the AND of two independent TX words can select a function or leave
the state unchanged. Count the clocks, the two hosts, the launch
and end effects, and any extra symbols needed for readout.

Starting from `53efaa81`, require a reconstructible exact-length
search, independent forward prediction, a small state-changing test,
a timing control and a traversal of every input state for every
function. A response accepted by the transport with incorrect state
counts as a failure. For the largest traversal, budget about 15 million
chip edges. Expect tens of minutes for RTL and several hours for
full gate replay. First check smaller runs, then allocate the
remaining [local budget](collective-protocols.md#initial-allocation)
according to measured cost. Reuse the public-pin runner, frozen
input hashes and four-process limit. Stop on any unexplained
discrepancy or host pressure. Retain attempts under
`build/collective/`. No physical layout, board or first-invention
claim follows from the search.

## The two drives and the extra two clocks

```text
    A, B  ───── X ──┬────► C ◄──────── V ──── E
    both            │      │                 ▲
    duplex          └──────┼────────────────►│
      ▲                    │                 │
      └─────────────────── U ────────────────┘
```

A and B each transmit on output 0 and receive U on input 0.
X is high when both release. The C and E inputs in bit order
are (X,V) and (X,U) respectively. These two devices drive U and
V, respectively, by sinking in the waiting and high phases. All
three wires have ideal pull-ups. The diagram's arrows are inputs.
The common clock source and the four quad host interfaces are
additional connections.

One raw test advances two phases. C has three low clocks and one
high, giving stride six. E has one low and eight high, giving stride
eleven. Each guard uses its own pre-edge samples of X and its
neighbor's output. At q = 0, set q to stride minus one if the test
succeeds. Otherwise subtract one, saturating at zero. To reconstruct
the wires seen by the other chip, keep **two** release bits for
each output. The bit newly computed at raw time t appears on the
pins at t+2. For C it is high if its pre-test phase is 1 through 4.
For E the interval is 1 through 2.

We use a source clock twice the guard clock. Clock edges of the
guards coincide with odd source ticks. Each TX symbol lasts eight
source ticks, the last of which is a low boundary. The guard sees
three copies of the bit, then zero. The program contains only two
words on A and B and three each on C and E. The two selectors
exchange data with their own hosts throughout. Their TX and RX
bits are charged at the same eight-clock period.

## Five states and two codebooks

Give the wire 11010. The first high launches both drive-waits.
The remaining four symbols arrive with the first test of C two
ticks away and E already eligible. At the first operation boundary
we are in state 0. Both delayed pairs have the same values at each
of the five chosen boundaries.

| Index | C | E | U | V | Four returned bits |
| --- | ---: | ---: | ---: | ---: | --- |
| 0 | 1 | 10 | 1 | 0 | 0100 |
| 1 | 5 | 6 | 0 | 0 | 1001 |
| 2 | 1 | 2 | 1 | 0 | 0010 |
| 3 | 0 | 0 | 0 | 0 | 0101 |
| 4 | 5 | 0 | 0 | 0 | 1010 |

[Feedback.lean](../../Pinwheel/Collective/Feedback.lean) defines
the simultaneous transition. [FeedbackIndex.lean](../../Pinwheel/Collective/FeedbackIndex.lean)
provides an index for the 36 slot-boundary states visited starting
from those five. Lean checks both outgoing transitions at each index
against the four raw steps. A high symbol rotates the five states.

Two independently written searches, [Python](../../scripts/collective/feedback.py)
and [Lean](../../Pinwheel/Collective/FeedbackSearch.lean), retain one
TX word for each tuple of five destinations at every exact length.
Applying more symbols to equal tuples always gives equal results.

| Symbols | Distinct tuples | Tuples returning to the five states |
| ---: | ---: | ---: |
| 10 | 594 | 60 |
| 20 | 70,253 | 3,028 |
| 22 | 109,351 | 3,121 |
| 23 | 127,487 | 3,124 |
| 24 | 143,067 | 3,125 |

**24 symbols are necessary and sufficient** to select any of the
5⁵ functions at a common length, including the swap forbidden for
one guard. This counts the operation itself. The direct codes
finish at the prescribed phases. They do not reserve time to report
each new state.

[The lower bound](../../Pinwheel/Collective/FeedbackMinimum.lean)
uses the missing tuple (4,0,1,2,3). Its first 12 symbols must leave
five distinct images. Its final 11 symbols must admit a preimage
for every target. These conditions leave 370 prefixes and 44 suffixes,
including repeated prefix images. None of the pairs works. A complete
shorter library could always be extended by appending a high symbol
and adjusting the target for that rotation.
[The optimum theorem](../../PinwheelWitness/FeedbackMinimum.lean)
therefore covers every length for these phases and timings.

## Conditional execution in one host word

Alice chooses any f. Bob chooses a single bit b. Both want the next
state, f(q) when b is one, q otherwise. The 32-bit solution works
as follows.

1. Set the neutral word to `000180ff` in hexadecimal, MSB first.
   This is the identity transformation. Bob transmits all ones to
   enable a step and the neutral word to suppress it.
2. Restrict Alice's codes to have ones wherever the neutral word
   has a one. Masking any code by the neutral word gives that
   exact word. With all ones her code passes unchanged.
3. Find 28 symbols taking the five phases to f(q)+1 modulo five,
   respecting the restriction. There are solutions for all f.
   Four further ones take one full rotation together with the extra
   step. During those four symbols the **initial** U levels give
   the signatures in the table. Both A and B return the new state.

This permits a choice of two arbitrary functions in two words.
Alice offers the alternatives in succession and Bob enables exactly
one. For a public table of arbitrary joint state transitions indexed
by local inputs a and b, Alice offers row a and Bob enables column b.
The cost is one word per column. Each owner can prepare the entire
TX stream without seeing the other's data. Intermediate samples
are visible. This makes no confidentiality claim.

[The witness module](../../PinwheelWitness/Feedback.lean) generates
numerical tables during elaboration. `plain` and `conditional`
verify all entries by kernel reduction. The generator supplies no
proof rule. `Library.read` checks every intermediate observation
for arbitrary sequences. The hypotheses refer to the raw timing
model. [The pin experiment](../../scripts/collective/feedback_pins.py)
checks launch, event times, all three wires, RX chunks, credits,
two possibly different end times and release independently.

## Clock and host contract

The calibrated scripts give the first TX bit at fast tick 338 and
the first slow test at tick 339. After the first EXCHANGE64 each
fast host offers 32 further bits when available and exports 32 bits
every 256 clocks. Count 5+32n bits on **each** duplex port for n
updates, at most 2,047 steps. Every guard receives one more match
than the ceiling of the raw length divided by its stride.
Once X returns to zero the guards consume the remaining credits.
C releases U on reaching idle, letting E finish even if it is the
last one running. E's idle sinks V. Scripts include a fixed wait
for both ends.

One slow tick of additional feedback delay breaks this design.
Starting at zero, a request for the constant zero function reads
as four with a delayed U and as one with a delayed V. Both are
valid signatures. Placing the two slow clocks on even ticks instead
samples four copies of every bit and loses the low boundary. In
that control the result 0000 is detectable. A correct host exchange
alone does not establish the logic of the answer.

```sh
lake --no-cache build Pinwheel.Collective.FeedbackMinimum
LEAN_NUM_THREADS=1 lake --no-cache build PinwheelWitness.FeedbackMinimum
python3.12 -B -m unittest test.test_collective.Feedback
python3.12 -B scripts/check-collective.py --tag feedback-example \
    --suite feedback --suite feedback_controls
python3.12 -B scripts/check-collective.py --tag feedback-tour \
    --suite feedback_full
```

The last suite is opt-in. An Euler circuit visits each input state
of each transformation once. Split it across eight launches, with
one extra positioning operation at each restart. The fixed waits
and the 2:1 clocks increase the measured budget estimate to about
21.1 million chip edges per model. Use fresh tags and the
[shared setup](collective-protocols.md#replay) for gate inputs.

[Scaling the state set](collective-scale.md) asks how the answer
changes if the second guard's high duration varies.

## All function and state pairs

In `feedback-02`, each of the 3,125 maps ran from each of the five
input states. The tour used the **32-symbol** monitored library.
There were 15,625 designated transitions and seven positioning
operations after a restart. The RTL and the guard-03 functional
models agreed on all 32 device traces, 21,062,320 chip edges per
model. This took 26,399.679 s. The gate run used the [frozen files](streaming-8x4-guard-release-20261228.md). See the [journal](journal.md#2026-12-30--complete-feedback-tour)
for the identities. These comparisons include host responses and
both guard completions. They exercise one path into each combination.
They do not quantify over arbitrary prior histories or propagation
delays.
