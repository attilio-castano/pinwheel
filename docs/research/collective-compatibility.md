# Can simultaneous driving beat an interactive conversation?

## The test

Each party has k independent positions. At each position a party
either needs the item (0), is neutral (1), or supplies it (2).
Can everyone meet their needs? Equivalently, at each coordinate
the sum must be at least two. The parties want the **same bit**.

Use [the one-wire circuit](collective-rules.md) as a starting
point. The coverage bound allows all suppliers to cooperate freely
on one side. Here give **each** side both kinds of input. In a
logical step either side can pull the wire low. Both see the result.
The next action can depend on everything heard so far. Compare with
an ordinary deterministic conversation allowing one speaker per bit,
even giving one side permission to keep the answer to itself.
The proposed separation concerns observations, with the complete
chip clocks, wiring, host bits and extra transfers charged separately.

The wire can report the union of the supplies at each position.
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
