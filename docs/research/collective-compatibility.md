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
