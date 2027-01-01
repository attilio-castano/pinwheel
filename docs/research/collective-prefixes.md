# When can an election do two jobs in the same slot?

[Both private clocks](collective-arbitration.md#two-exact-interfaces)
measure the position at which a participant loses.
What can we put into the resulting schedule without
changing any loss or tie? Allow a fresh subset of
participants each time. Higher priority wins and
all ties at that priority stay live. Use one bus
and a common strobe. A participant may know its own
priority, its local flags and the codebook. Nobody
needs the active subset or a previous reply to
prepare the TX data.

## The problem and a prediction

Each priority i needs r(i) private flags. Return
the winning class and the componentwise OR of
its flags. Offer one arbitrary Boolean per entrant
at every slot at which the remaining group has
no binary split to perform. Disable new losses
on that branch. The result at tick four should
then be an existential query on that group. Tick
six should also distinguish unanimous and mixed
support. The second tick can help, but use only
tick four as the decoder input for the first
comparison. Keep the terminal clock dates for
every participant. Thresholds, requests and real
readout still have to be paid for.

In particular, a short code for a priority can
start transmitting its flags while other priorities
are still using those same slots for election.
It can do this without knowing who won. Compare
with the sum of worst-case fixed priority width
and largest collection of flags. Bound resources
by the number of data slots on the same strobe,
then compare complete elapsed costs at the pins.
A small worst-case test is 16 classes, the highest
with four independent fields and the rest with
none. Predict a change from eight to five slots
and try nonempty fields at several levels too.

## Mathematics to check

1. Number bits by their *remaining* width, one
   for the last bit. In increasing order of the
   distinct classes write d for each adjacent
   split. Expect a valid list exactly when each
   d fits and the largest value on every nonempty
   interval occurs just once. This is a
   [unique-maximum coloring of a path](https://arxiv.org/abs/0912.3004).
   Reversing the numbering gives unique minima.
   Try constructing the least numeric codes and
   count which coordinates can be changed freely
   without disturbing any pair.
2. For programs preserving the loss clocks of
   some binary election, prove a lower bound on
   the slots required by the flags. At a split
   any pair on opposite sides must retain the
   correct high member and remove the low one
   **in that slot**, for all flag choices. So
   that slot should have no variable bit for
   either participant. Count the free slots on
   every path. Optimize the resulting
   [alphabetic minimax tree](https://arxiv.org/pdf/0810.5064#page=1)
   with leaf weights r. Try placing blocks of
   size 2^r in priority order at aligned integer
   offsets. Distinguish arbitrary payload codes
   from OR of tied senders whose clocks must agree.
3. Try to defeat the lower bound outside those
   hypotheses. With unrestricted drop masks a
   slot can combine a comparison of some pairs,
   a query on others, and deliberate silence.
   In particular, test whether dropping the tree
   timing requirement permits a shorter election
   **while retaining all ties**. Include a negative
   control where an ordinary numerical priority
   code locally treats the data as additional
   priority bits. It can lose OR information.

## Scope

Use the [current limits](collective-protocols.md#initial-allocation),
one host experiment at a time after the scheduled
replays. Begin with proofs and constructive cases.
For initial searches allow 1.8 million live cases
per partition and 50 million tested transitions,
20 minutes CPU per attempt. Keep every failure with
a fresh tag. In host tests include every nonempty
subset for small trees, independent tied payloads
and direct clock checks. Register the connected
and digital pilots separately after costing them.
The compact schedule is a workload prediction,
with no change to the instruction set or layout.
