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

## Which schedules can actually occur?

The condition in item 1 is exact. For example
the adjacent remaining widths 1,3,2,1 fit in
three bits. A least realization reads

    000   001   100   110   111

For the first and last class the loser pays three
detector hits. Restrict to the last three and it
pays two. The profile 2,1,2 fails at the full
interval. The shared middle segment would have
to be above the first split and below the second
one at the **same level**.

[Splits.Book](../../Pinwheel/Collective/SplitsBook.lean)
uses zero-based k=d−1. A cut fixes a zero on the
left, a one on the right, and equality above k.
This is equivalent to strict order and the prescribed
private charge. [Every interval](../../Pinwheel/Collective/SplitsInterval.lean)
has a single peak by concatenating its cuts.
Two successive intervals cannot have equal peak
height since they share an endpoint. The larger
of the two determines the comparison of the
extremes (`Displays.query`).

[The compiler](../../Pinwheel/Collective/SplitsCompile.lean)
starts with all zeroes on the left. At boundary
k, set bit k and clear every less significant
bit. Leave the higher bits unchanged. If k were
already one there would have been two equal
peaks with no higher one in between. Thus every
cut is correct. Every one the algorithm writes
is required in **every** realization, since it
persists until a higher cut. This proves feasibility
(`possible`) and componentwise minimality
(`least_bit`, `least_code`). For a nonempty
profile the largest d is also the minimum width.
A single class needs no splits. The result is
about prescribed clocks. Forgetting the clocks
allows denser labellings of the same order.

## A query preserves the election

At a slot let each participant use one of two
instructions in the [two-mask language](collective-admissions.md#two-masks-per-slot).

| Instruction | Offer | Drop if yes |
| --- | --- | --- |
| Split | priority bit | local bit zero |
| Field | arbitrary flag | never |

[Alignment](../../Pinwheel/Collective/ElectionSlot.lean)
requires every pair with the same earlier priority bits
to use the same instruction. A field requires a common
underlying priority bit among those still tied.
The flags themselves need **no** agreement. This is
a check on the codebook, independent of who shows up.
Different branches can do different things in a
single slot.

[Preservation](../../Pinwheel/Collective/ElectionRun.lean)
pairs each real participant with the corresponding
participant in an ordinary election using only the
priority bits. They have the same eligibility at
each step and the same relay and detector charges.
A query can change a losing pulse's phase from early
to late. The proof allows that change. It can never
change the set of surviving participants or either
terminal date. [Election.physical](../../Pinwheel/Collective/ElectionClocks.lean)
gives the resulting public samples and the two actual
fetch dates with the usual `Inhibit.program` startup,
contacts and drain. Builds `election-proof-01..04`.

[Read any field](../../Pinwheel/Collective/ElectionReport.lean)
at slot j by taking B low at offset 12j+4.
This is the OR of all flags among the maxima of
the j-bit priority prefixes. If the prefix has
isolated the highest priority, these are **all**
winning senders. A field can also intentionally
be sent earlier, producing an aggregate over a
coarser group. The result ignores future bits and
every earlier field. The theorem covers the
sampled trace. Extracting data through a packet
interface has a separate cost.

## A stronger bound to try

The clock hypothesis might be weakened. Suppose
there is one sender per priority in an isolated
pair, the offer and drop masks are arbitrary
functions of private data and position, and the
first loss of the lower member in each pair has
a fixed date independent of *both* payloads. Require
a single participant to remain live and its data
to be decodable from the public answers. Require
neither ordered splits nor consistent tree distances.

In a contiguous interval of classes, consider the
first slot making any deletion in any pair. Some
lower participant must always drop and some higher
participant must always speak. The guaranteed drop
forces **every** priority in that interval to have
a constant singleton offer at that slot. Otherwise
the pair with the guaranteed dropper could lose at
two different dates, or in the wrong order.
All possible droppers must be below all possible
speakers. Split the interval just before its first
speaker, delete this constant column, and recurse
on both sides. A slot with no possible deletion
can instead be credited as one possible payload
bit for every priority. This suggests the very
same alphabetic tree lower bound with no timing
tree assumed. Test the inference in Lean and then
challenge data independence itself.

### A tree follows from pairs alone

[Alphabet.lower](../../Pinwheel/Collective/AlphabetTree.lean)
checks the stronger argument. Use any local pair
of masks at each position, independently programmed
from the sender's class and payload. Give the decoder
the tick-four answer in every slot. It need only
identify the data on singleton runs, even if it
knows which singleton. No extra bit comes from
a secret decoder state, a later query or timing
the individual senders.

Assume [stable duels](../../Pinwheel/Collective/AlphabetDuel.lean).
A singleton stays live. For each i<j there is
some round in which i listens for a loss for
all its payloads, j speaks for all its payloads,
and **neither** can suppress the other at any
earlier round. This is precisely what correct,
payload-independent first deletion in a two-way
contest requires with the two masks. Neither a
tree order on these dates nor larger groups are
assumed. Input rows use naturals. Extend unused
values by a copy of the row for zero.

The previous argument works with one detail.
At a deciding column every class has a fixed
singleton offer, including classes that do neither
job. The known dropper itself can never speak
because of singleton safety. If *any* other class
could speak, the pair with the known dropper would
require it to speak always. Divide just before
the first such speaker. No pair internal to either
side decides at this position. In each subproblem
the column can therefore be forgotten. In an
undecided column give every class credit for up
to one payload bit and proceed without a fork.

[Removing fixed columns](../../Pinwheel/Collective/AlphabetPayload.lean)
is sound even for a nonlinear encoding. The
remaining number for each i is at least r(i),
by injection of 2^r(i) distinct messages. Thus
the constructed tree has leaf depth plus r(i)
at most the original word length for every i.
The proof allows the masks to be arbitrary at
each step but fixed before the interaction. It
leaves open data-dependent losses, observing
both ticks or obtaining private readback.
Builds `alphabet-proof-01..03`.

## Try removing the clock assumption

Fixed dates might be unnecessary when all winners
must survive. Use only one public answer per slot,
fixed local offer and drop masks, and no new entrants
during the election. Commit to one unchanged
zero-flag sender and a second independent sender
per class. Test cohorts in increasing priority,
keeping all earlier participants present with
unchanged private data. This preserves the following
potential resource even in a nonlinear encoding.

* Adding a new highest priority can only move the
  transcript upward in binary order. As long as the
  record is unchanged, every earlier sender takes
  the same decisions. The first change must be a
  one from the newcomer. There must be a change,
  since the old winner has to lose.
* Let the newcomer submit all zero flags. Add a
  second participant at the **same** priority with
  any of 2^r possible payloads. The first changed
  bit k from the previous paragraph must remain one.
  The zero-flag sender is a winner in each case,
  so it never stopped offering. The other replies
  can change again in either direction. These 2^r
  transcripts must be distinct even when arbitrarily
  many previous senders interfered.

Let x be the previous record and q=2^r. Predict
that one of the tied trials must reach at least

    q · (floor(x/q)+2) − 1.

Otherwise every result lands in the block of x
or the next block with its last position removed.
If k is above the low r bits, the first block is
unavailable. Otherwise exactly half the positions
in each block have that bit set and the final
position is one of them. Either way there are
strictly fewer than q possibilities. Choose the
largest trial as the fixed past and repeat. No
need to activate 2^r participants at once.

Try formalizing this independent of the fixed-date
argument. It could prove the *same* lower bound
even with completely payload-dependent suppression.
Challenge the fixed-offer assumption and the
requirement to keep every winning tie live if it
works. The calculation uses the ordered answer
at tick four only. Two samples per slot require a
different proof.

### Pricing the blocks

[Alphabet.used](../../Pinwheel/Collective/AlphabetBlocks.lean)
starts from 0. For each class round the current end
up to a multiple of q=2^r, then advance by q.
The interval [rounded start, new end) is reserved
for this class. Recurse down any alphabetic tree
of height budget w, splitting the available
aligned interval into halves. The greedy end can
never overrun the corresponding interval, including
with earlier unused space. Thus `Alphabet.bound`
gives used ≤ 2^w for the stable-duel model.

[Alphabet.level](../../Pinwheel/Collective/AlphabetLevel.lean)
finds the highest differing bit of two block bases
by the first exponent at which division agrees.
`Split.both` puts that difference above **both**
payloads. Disjointness gives room on the lower
side and alignment is necessary on the upper.
Local builds `alphabet-proof-04..05`.

## Timing can vary when a tie must survive

[Anchor.lower](../../Pinwheel/Collective/AnchorLower.lean)
proves the block bound for these nested tests.
Starting from an empty group, consider the priorities
in ascending order. For every already chosen group g,
add a fixed entrant a at the new level and require
it to stay live while all earlier entrants lose.
Then add one other row here with variable data.
In every tied run the original a must still stay
live, and the public data words must distinguish
all 2^r choices. This is a necessary subfamily of
the OR problem. Choose a with all-zero flags. No
change outside the new rows is allowed. There
are at most **two simultaneous senders per class**.
Distinct data choices for one port are represented
as alternate rows. They need never be used together.

This time no assumption ties the loss date to
the pair, or even to the classes present.
[Here is the step](../../Pinwheel/Collective/AnchorChange.lean)
in the actual `Inhibit.play` recurrence. As long
as previously active senders see the same public
answers, their states stay identical, because
the old winner maintains presence. If the
additional entrant ever changes an answer it
must first turn zero to one. Neither later
changes nor an enabled blank can undo the
strict increase in the numerical transcript.
Furthermore this particular one is forced in
*every* tied run keeping the entrant eligible.
Its offer at that tick was fixed in advance.

[The injection](../../Pinwheel/Collective/AnchorRange.lean)
clears bit k of the low r bits in the old block
and leaves it unchanged in the next one.
When k≥r only the second block is possible.
[Counting](../../Pinwheel/Collective/AnchorCount.lean)
therefore fits every short answer into q−1
positions. [Choose a long trial](../../Pinwheel/Collective/AnchorTest.lean)
and continue with that one group as the past.
For the very first class just count distinct
answers. At the end used ≤ 2^w, exactly as for
stable duels. The two proofs have different
hypotheses. The stable-duel proof needs no tie
challenge or large group. This proof requires
the nested groups and fixed masks, but allows
arbitrary loss dates. It does not require a
particular coding of the payloads or an ordinary
binary comparison at any slot.

For widths (0,1,0) a count of outputs gives
four, but used is **five**. Two slots cannot
suffice even if a clever choice of masks moves
a loss to an earlier clock on one payload.
An oracle observing more than the one-bit public
answer, a helper changing masks in response to
the trace, or a protocol allowed to drop a tied
winner is outside the argument. Local builds
`anchor-proof-01..06`.

## The exact price

[Priority.optimal](../../Pinwheel/Collective/PriorityTrials.lean)
combines this lower bound with a compiler. Given
the payload widths r in **increasing** priority
order, start E=0. For each class reserve the block

    q = 2^r
    B = q · ceil(E/q)
    E = B + q

Then w slots are possible precisely when E ≤ 2^w,
including a zero-width answer if E=1. Cost is in
public answer positions, one per twelve-clock data
slot. Keep local masks and the common strobe fixed
in advance, arbitrary sets of participants, all
winning ties eligible and one bit of observation
per slot. Earlier losses can depend on payloads.

* [Emit](../../Pinwheel/Collective/PriorityProgram.lean)
  the w−r high bits of B as ordinary comparisons
  and the r low positions as arbitrary local flags
  with no new drop. This is local computation. Each
  position can have different roles for different
  participants. There is no need for a feedback
  path into the TX schedule.
* [Align](../../Pinwheel/Collective/PriorityAlign.lean)
  the uses of each column along every live branch.
  A prefix with k bits remaining compares
  [the bases divided by 2^k](../../Pinwheel/Collective/PriorityOrder.lean).
  By the time any field is reached, all lower
  priorities have lost. Any highest priority
  sender remains eligible throughout.
* [Read the same samples](../../Pinwheel/Collective/PriorityPublic.lean).
  At the winner's priority levels take its base
  bits. At its field levels take the OR of all
  flags there among **all** tied senders.
  [Decode](../../Pinwheel/Collective/PriorityDecode.lean)
  by finding the unique block containing the public
  number. The low r bits give the payload. In
  particular when one tied sender has no flags,
  the entire payload of its peer is recovered, so
  the construction meets the lower-bound challenges.

The equivalence itself uses exactly the nested tests
in `Anchor.Works`. Every solution of the full OR
problem must pass those tests, and the construction
works on **all** nonempty groups. The lower bound
does not require recovery of the priority itself,
which the construction provides anyway. Builds
`priority-proof-01..07`, standard axioms only.

### Two small optima

| Payload widths in priority order | Blocks in decimal | Width |
| --- | --- | ---: |
| 0, 1, 0 | [0,1), [2,4), [4,5) | 3 |
| Fifteen zeroes and a four | [0,1), …, [14,15), [16,32) | 5 |

In the second case use `0xxxx` for a lower
priority and `1ffff` for the highest with the
four requested flags. The word `01111` is
unused. Participants with the top priority and
flags `0101` and `1010` should give `11111`.
A decoder treating the payload itself as priority
would get `11010` and discard the other winner.
A fixed four-bit priority followed by four flag
positions costs eight slots. The one-sample optimum
saves three slots, 36 clocks before closing costs.
In both examples the actual layout, wire timing
and cost of exporting the whole record remain
separate questions.

The one-bit price raises a new question.
Can the other tick run an independent decision
in the same slot? Try a
[reciprocal handshake](collective-reciprocity.md)
with the two offers controlling each other's
future eligibility.

## Host and pin plan

Use the [generator](../../scripts/collective/priority.py)
with the [independent tree recurrence](../../test/test_collective_priority.py).
Exhaust widths 0 through 3 on one to seven
classes. Exercise every nonempty subset of the
entries of four small codebooks at both layouts.
Try all 256 pairs of four-bit flags with three
older participants, checking the two private dates
against integer labels and the output against OR.
Also compare a class split incorrectly continued
through its fields. These are under the initial
host budget.

Only after the host checks, select
`priority_small priority_control priority_edit priority_compare`
from the [pin schedules](../../scripts/collective/priority_pins.py).
Use up to 550,000 source edges and a joined boot.
Expect 12 sessions including the deliberately wrong
result. Read whole records with one additional
listening port in ten of them. In the other two
take just parity over all public answers. One flag
edit should change one bit in a single offer packet,
advance the reader by four ticks, keep both private
clocks at all four participants and flip the final
parity reply. Measure the full service time at both
layouts with and without a class 15 offer. In short
sessions the last RX transfer may dominate the
nominal slot saving. Defer RTL and gate decisions
until the actual cost is known.

### Results from connected uploads

At `c6848b82`, `priority-test-01` passed five host
checks. The 12 joined source runs in
`priority-source-01` finished in 17.770 s. The
extra listener recorded the requested flags 1111
while preserving both tied senders. Continuing
the competition through the payload instead gave
1010 and retained only the second sender as
predicted. Changing one TX bit of one sender took
the tied flags from 1110 to 1111. Its RX parity
changed from zero to one and the raw trigger
advanced from 423 to 419 without changing any of
the four participants' private dates.

| Four-sender cost | Aligned fields | Separate rounds |
| --- | ---: | ---: |
| Active slots | 5 | 8 |
| TX bits | 138 | 201 |
| Raw parity sample for (15,15) | 419 | 455 |
| Raw parity sample for (14,0) | 427 | 475 |
| Cold start through full host release | 1,973 | 1,989 |

Read the record through the independent whole-word
listener in these four comparisons. Parity here
is over the **encoded** word, so its bit can change
with the layout at a fixed decoded record. The
sampling date includes credit consumption by the
meter. Savings of 36 clocks in the slot schedule
gave only 16 elapsed clocks after host service.

### Replay decision

Use all four suites in the order above, including
the deliberately wrong comparison. Predict 357,689
chip edges and trace digest
`12d5bc6de98c9bd703036c9d4e33d6ac03b3169898ef6630b68f33cddf3fe913`.
Allow 400,000 chip edges per model and source
regeneration under the [same comparison rules](collective-arbitration.md#replay-decision).

### Digital comparison

`priority-01` at `e87db762` took 208 seconds.
All 12 sessions, the predicted trace digest
and 357,689 device edges matched. Compared
the suite files byte for byte across RTL and
zero-delay guard-03 gates. All results matched
the earlier source pilot outside the source
flag and partitioning. Result digest
`78b5c08edc3aedb3e71450b35e0adceba28b143b9dc8b4c4a83a8c29f9ef7714`.
The deliberately incorrect comparison was
reproduced too. Retain the local
`build/collective/priority-01/passed.json`,
suite JSON files and pilot. This tests none
of the physical margins.
