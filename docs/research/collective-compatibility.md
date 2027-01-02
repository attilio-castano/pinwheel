# Can simultaneous driving beat an interactive conversation?

## The test

Begin with two parties, each with k independent positions. At each position a party
either needs the item (0), is neutral (1), or supplies it (2).
Can everyone meet their needs? Equivalently, at each coordinate
the sum of these two trits must be at least two. The parties want the **same bit**.

Use [the one-wire circuit](collective-rules.md) as a starting
point. The coverage bound allows all suppliers to cooperate freely
on one side. Here give **each** side both kinds of input. In a
logical step either side can pull the wire low. Both see the result.
The next action can depend on everything heard so far. Compare with
an ordinary deterministic conversation allowing one speaker per bit,
even giving one side permission to keep the answer to itself.
The proposed separation concerns observations, with the complete
chip clocks, wiring, host bits and extra transfers charged separately.

For more parties keep the rule that every need requires some
supplier. The sum test applies only to a pair. The wire can
report the union of the supplies at each position.
If either party sees an uncovered need, let it veto by **continuing
to sink the same wire**. Low in a final otherwise empty slot means
failure. Once a requirement is missed, it does not matter whether
a later item was supplied. Can this short circuit fit in just three
chips per party including the local sources? The local need wire
stays on its own side. Try to align the takeover with a whole data
body. Both requesters should read the answer in normal RX. Account
for the second detector still waiting after a veto, all command
receipts and the time to release. The remaining clocks might reveal
more than the one answer.

## Comparisons

[Impagliazzo and Williams, definition 4.5](https://www.ias.edu/sites/default/files/math/csdm/09-10/rimpagliazzo_communication_complexity_and_synchronized_clock.pdf#page=7)
describe adaptive AND protocols. In our polarity convention the
channel returns the OR of the two sink bits. Count **every** use
including silence. Their connection measure charges a particular
outcome. We use [the binary conversation](../../Pinwheel/Collective/Conversation.lean)
to compare worst-case lengths for a total function.

1. Reversing the order of the second argument should give a
   triangular matrix with 3ᵏ diagonal ones. Prove a binary lower
   bound and a matching encoding. Check the stronger lower bound
   for an adaptive shared wire by expanding its decision tree.
2. Check a schedule which makes precisely k+1 logical observations
   sufficient. Connect each time to the loaded instructions, with
   the TX service and idle requirements explicit. Challenge it by
   skewing a local input and by taking over too late.
3. Check small cases exhaustively in the mathematical model. Check
   selected short and long traces, role reversal, early and late
   veto and reuse against the complete simultaneous session. Then
   replay RTL and the frozen guard-03 functional netlist.

Start from `312c3287` on the local branch. Keep the
[protocol allocation](collective-protocols.md#initial-allocation)
and the [same reproduction rules](collective-protocols.md#replay).
Use at most another million RTL chip edges and a smaller gate sample
after the ongoing run, with short source pilots first. Keep failures
and stop a run on unexplained divergence or resource pressure. No
new layout or electrical assumptions.

## Scale test

The common answer gives a stronger counting test. With r parties,
for each position allow one of r+1 accepting profiles. Either
everyone is neutral, or exactly one party supplies the item and
everyone else needs it. The conjecture is that a fixed rectangular
transcript cannot accept two distinct such vectors of profiles.
One rejection also needs space. Compare the cost per split of an
ordinary blackboard protocol with the cost of a shared OR. Ask
whether a single shared line can win even counting **all raw
samples through the answer**, including the boundary clocks.

At r = 31, k = 62 this predicts at least 311 conventional broadcast
bits versus 251 shared raw clocks from first offer through the data
sample. Test that case with 93 devices in the simultaneous source,
then RTL if the small pin cuts agree. Include an uncovered last need
and a positive run using the same images, with all hosts reading.
Keep the million-edge budget. The period before the first offer
must be independent of all choices on the shared line. Count
startup, capture, tail and export costs separately. Do not infer
electrical feasibility from digital fan-in.

## Can the advantage survive a cold start?

[The counting proof](../../Pinwheel/Collective/Compatibility.lean)
worked for r ≥ 2 and k ≥ 1. With at most w contributors per observation,
any correct deterministic plan of depth d obeys

\[
  (w+1)^d > (r+1)^k.
\]

The choice of participants and tests can depend on earlier observations.
To count, refine every low by the position of the **first** sink. With
the same refined transcript any one party can be exchanged between two
runs. Its own terminal decision follows the donor's, another party's
follows the recipient's, even for private terminal functions. Two
different accepting profile vectors as above cannot share a code. Move
the unique supplier out of a differing column while leaving somebody
else's need there. This rejects. At least one further code has to reject.
`Blackboard.Plan.strict` encapsulates this argument.
`Compatibility.optimal` gives both directions for w = r.

Try to beat the w = 1 bound for **total worst-case synchronous clocks**
at r = 31 and k = 4096. The comparison gives the ordinary conversation
free local computation, one reliable public bit per clock, and no
load, turnaround or readout overhead. It allows interaction and word
compression. It assumes zero error on every input, a public speaker
schedule determined by the transcript and no timing, identity or silence
side channel. Both sides may encode their private data locally before
time zero. Pinwheel gets one independent local quad port per endpoint
and a shared ideal digital wire which can combine simultaneous drivers.
Charge all initialization, TX refills, drain and release. Report chip
edges and local host traffic separately. A crossover would concern
elapsed time across a **single** communication cut under these terms.
It would give no area, energy or hardware frequency comparison.

A change to try from `b46284aa` replaces the duration-limited veto.
Remember an uncovered need **privately** by entering idle early.
At end of data, release both the shared wire and the private need
so all remaining detectors see a match. Sample the idle transition
a few clocks earlier to separate the two cases. Reuse the need
transmitter to send a one-clock veto at one of two times, and
unconditionally pull low at the later time to conceal it. A fourth
endpoint per party should need to read only one bit. Check whether
the **entire** common waveform then depends only on the supply union
and the decision. Charge any synchronization or marker wiring.

First check small cases, repeat uses, refills, timing controls, and
then one 31 × 4096 trace in the simultaneous source. Try up to 3.4
million additional RTL chip edges, a smaller functional gate sample,
and bounded formal checks of the deadlines. Keep the same allocation
and stop conditions. The earlier three-endpoint proposal and its skew
checks remain separate tests.

## A veto after the last bit

The four-program solution works on an ideal common clock. The coupled
proof covers all inputs under the host service conditions below. A
simultaneous session from cold reset checked a 31-party, 4,096-item
case in 18,946 clocks, including every local transfer. The comparison
is the **20,481-bit worst-case lower bound**, even allowing the
serial parties free compression and a bit every clock. A short
serial transcript on a particular input is still possible.

As an example, each controller has a list of interfaces it exports
and a list of interfaces it requires. Before enabling a group of
controllers ask whether every dependency is present. Assume one
export can serve any number of consumers. The test ignores versions,
cycles, capacity and the identities of providers. More generally it
checks inclusion of the union of the demands in the union of the
supplies. Local supply and demand for the same item can be folded
into supply under that rule.

Every party installs [the same four programs](../../scripts/collective/final_veto.py)
in parallel, five words each. Each program has one independent
quad port. Only D is shared between parties. Low denotes a sink.

| Endpoint | Action | Local wiring |
| --- | --- | --- |
| O | Stream the supplies onto D. Mark the result time, then mask the cleanup. | Output 1 to Z |
| N | Release Y for each need. After TX, wait for V low and pulse D. | Output 0 to Y, input 0 from V |
| A | Wait for D and Y high. On the final boundary and in idle, pull V low. | Inputs D, Y and output 0 to V |
| R | On Z low capture D once and halt. | Inputs D, Z |

All times below are pre-edge values, with the first clock of START
numbered 0. The two TX streams stall until the first exchange.
D and Y are low from 94 through 337. A sees its first eligible test
at 98. Its initial V marker at 98 and 99 is ignored.

* Position j begins at 338 + 4j. For three clocks D is high iff
  nobody supplies j. Y is high locally iff the participant needs j.
  On the fourth both go low. An uncovered need therefore first
  triggers A at the **first** clock of a body.
* Write E = 338 + 4k. At E all O and N release D and Y. Even a
  participant with no uncovered need gets a match then. If t is
  A's first hit, V is low continuously from t+4. A hit at the
  very last position, E−4, makes the deadline exactly.
* N first tests V at E. It sees low either at E or at E+4. Its
  one-clock high-phase enable sinks D six clocks later. O strobes Z
  at E+6, then masks E+10 on D regardless of the answer. All R
  sample the **same bit** at E+6. High means accept. Only the two
  outcomes of each local test survive the timing conversion.
* The registered decision at E+8 pushes the selected bit into
  each reader's empty FIFO. At E+12 every device has had time
  to finish. The hosts export and acknowledge one bit per R,
  then release ownership.

This is a small change to the early veto but a different public
protocol. After a failure the supplies continue to be visible.
[Launch.equalTrace](../../Pinwheel/Collective/FinalWire.lean)
proves that from 94 through E+11, inclusive, two compliant runs have
identical raw D waveforms **iff** their supply unions and verdicts
agree. Flipping need to neutral can change only the result slot.
Every participant can infer the available interface set from D.
Nothing here hides local status, individual pin currents or side
information.

### From the instructions to the receiver

[FinalPrograms](../../Pinwheel/Collective/FinalPrograms.lean)
checks the actual words. `Span.transmit` uses the engine's TX bit
history to prove the drives, including the reservation clocks.
[WaitClock](../../Pinwheel/Collective/WaitClock.lean) and
[Sense](../../Pinwheel/Collective/Sense.lean) specify a
drive-wait and a single guarded stream in terms of the first raw
match. [FinalTiming](../../Pinwheel/Collective/FinalTiming.lean)
follows the final pulses, idle and the returned bit. The coupled
`Launch.complete` obtains the decision at every RX queue and the
individual completion times. It derives all the local matches.

The hypotheses are the four executions of the sampled-ready
engine per party on a shared clock, the stated digital wiring,
positive k, aligned fetches at 91, initial counts, empty sensor
queues, no restarts for A or N before the deadline, TX blocked
until the first reservation at 337 and the right accepted bits
at each reservation. These include host service assumptions.
[FinalBudget](../../Pinwheel/Collective/FinalBudget.lean) checks
the schedule arithmetic and that credit at the specified posting
times implies the required bit deadlines. The general proof does
not derive these credits or every host receipt from the serial
quad signals. The complete sessions test those obligations.

| Cost | Clocks or count | At k = 4,096, r = 31 |
| --- | ---: | ---: |
| Cold reset, five writes and COMMIT | 1 + 6 × 245 | 1,471 clocks |
| START through program deadline | 350 + 4k | 16,734 clocks |
| Read, ack, release in parallel | 248 + 248 + 245 | 741 clocks |
| Total elapsed | 2,562 + 4k | 18,946 clocks |
| Chip edges | 4r × elapsed | 2,349,304 |
| Local host transactions | r × (34 + 2⌈k/64⌉) | 5,022 |
| Data loaded into TX | 2rk | 253,952 bits |
| Program words | 20r | 620 |
| Local wires, excluding host and clock | 3r | 93 |

Each transaction has a 176-bit request and a 208-bit reply. The
cache, clock source, host bandwidth, 62 D outputs, 62 D inputs
and 124 independent local ports deserve explicit cost in any
implementation. The comparison grants no physical feasibility
at that fan-in. The power-up test assumes that the inputs are
pulled high through installation. All devices have the same boot
length, and all their outputs are checked released through COMMIT.

At 31 parties the first cold win against the lower bound is k = 2,562.
For another transfer with the same programs it is k = 1,091.
Even independent private compression needs at least 6,493 bits per
party for a 4,096-item word. Otherwise two different local words
must have the same description, and the other parties can supply a
context separating them. [Pair.onePort](../../Pinwheel/Collective/Trit.lean)
rules out a single fixed-schedule input port carrying just 64
variable TX bits per 248-clock transaction in the 20,480 clocks
available. It does not rule out other input encodings, prior
information or a different interface.

### Two parties

The exact binary costs for k ≥ 1 are ⌈log₂ 3ᵏ⌉ for a private
answer and **one more bit** for a common answer. Pair each
little-endian ternary word x with the digitwise complement of x.
With the complemented words as rows the decision on row i and
column j requires digitwise i ≤ j. Hence the matrix is upper
triangular with ones on the diagonal. It needs 3ᵏ generators over
the binary field. This holds even when Alice uses her own input
after the last bit. If both need the answer, each transcript is
monochromatic. Its accepting and rejecting subfamilies respectively
need at least 3ᵏ and 3ᵏ−1 rows. Adding a constant one to the latter
spans the former. This proves the extra bit. Pack Bob's word in
binary, and let Alice respond if required. See
[the rank proof](../../Pinwheel/Collective/TranscriptRank.lean)
and [the encoder](../../Pinwheel/Collective/Trit.lean).

For 62 items, the comparison is 99 or 100 bits against 63 shared
observations. These are logical counts. A bit every clock on an
ordinary link would already be quicker than this Pinwheel
implementation with two participants.

### A strong serial baseline to try

The binary subcase without neutral parties is closely related to
[multiparty disjointness](https://eccc.weizmann.ac.il/report/2015/002/).
The objective here includes neutral entries and just one output.
[Kowshik and Kumar, section III-A](https://arxiv.org/pdf/1105.1242#page=8)
give an efficient prefix strategy and a fooling-set lower bound for
the complete coordinatewise AND. Complement the inputs to get the
supply union. Try to report **only new** supplies, then ask each
participant for one veto bit about the still missing items. Count
full deterministic worst-case lengths, including prefix rounding,
and test encoding and decoding without a table of 2ᵏ subsets.
Use short integer tests and the same 31-party examples, locally
and without further simulator time.

### A serial construction within 56 bits

[The integer implementation](../../scripts/collective/prefix.py)
uses the public set of unresolved positions. When m speakers remain
and u positions are unresolved, the next speaker reports its fresh
supplies, a subset S of size c. Give this subset a codeword of length

\[
  Q(m,u)+e(m)-Q(m-1,u-c),\qquad Q(m,u)=\lceil\log_2 (m+1)^u\rceil,
\]

with e(m) = 0 for powers of two, 1 otherwise. Every subset with
the same c gets the same length. The encoder orders subsets of that
size by their binary words, with one first. The decoder knows m
and u. It follows the canonical prefix code until a whole interval
of that size is reached, then unpacks the chosen subset. Neither
needs the other parties' inputs. There are only u+1 intervals.

For Kraft's inequality, each term of the numerator of the sum
is bounded by \(2^{Q(m-1,u-c)} \le 2^{e(m)}m^{u-c}\).
Summing over subsets gives at most \(2^{e(m)}(1+m)^u\), which
fits the denominator. Message lengths telescope. If positions
remain at the end, ask each party to flag whether any of its
needs is among them. All-neutral inputs attain every term.
Unless the union is complete even the last speaker must take
part in the veto phase of this particular code.

For 31 parties the worst case costs 5k + 26 + 31 bits, versus
a lower bound of 5k + 1 for **any** deterministic serial strategy.
Both 4,096-item examples take the full 20,537 bits with this
code. This bounds the unknown optimum for those dimensions
within 56 bits. The union step follows the block-broadcast method
cited above. The sender identities can disclose more than the
single-wire waveform. We charge no time for local computation.

```sh
python3.12 -B -m unittest test.test_collective_prefix test.test_collective_final
lake --no-cache build Pinwheel.Collective.Trit Pinwheel.Collective.FinalBudget
```

The tests check the two full examples, all subsets for widths
1 through 8 at eight sender counts, and every ternary dataset
for (parties, items) = (2,3), (3,2), (4,1) and (5,1).
The prefix argument is on paper. The binary lower bounds and
exact two-party encoders are checked in Lean.

[The timing window](collective-window.md) tests whether the same cold-clock advantage can survive a bounded displacement on D.
