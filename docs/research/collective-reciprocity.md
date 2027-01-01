# Two parties commit on the same wire

[Priority and fields](collective-prefixes.md) use one
answer at a time. There is a second observation at
the tail of each pulse. Can we replace the single
vote by two independent offers and make their
acceptance reciprocal? Try a simultaneous operation
that cannot be implemented by doing the same two
deletions in either order.

## A slot with two decisions

Use the same relay, guard and detector as in
[arbitration](collective-arbitration.md), with
new contacts. Let each currently eligible participant
offer either A, B or nothing. The decisions a and b
say whether each offer occurred. Give every participant
two independent bits D and E. At the end of the
slot, inhibit those for which (a and D) or (b and E).
Renew earlier losses throughout. No always-eligible
participant needed if both sets are empty. Keep an
empty set empty until specifically told otherwise.

| Slow tick in slot | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8–11 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| S high | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| Private TX releases Y | A | 1 | B | 1 | ¬D | 1 | ¬E | 1 | 1 |
| Common marker sinks bus | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 0 |
| Resolved bus low | 0 | 0 | 0 | 0 | a | 1 | b | 1 | 0 |

Give all TX devices **two clocks per guard tick**.
A four-clock TX cell sampled on its second clock
and the boundary should supply exactly one choice
in a pair of slow ticks. For S use a fixed sink on
the boundary and on the first LOW cycle, then a
programmable two-cycle HIGH. For Y leave the
boundary released. Offset the marker source by one
slow clock, with a programmable pull at 5,7. Six
fast TX bits per slow slot per source. Check startup,
S and bus closure, all drains and the special last
boundary explicitly. Another option is a second TX
per contact to keep all devices at one rate.

### Prediction about the memory

The relay fires at 0 or 2, or stays quiet. An
eligible detector can first fire at 4 or 6.
It uses the same nine LOW clocks and one HIGH
as before. The next test is twelve ticks later.
If it held at 4, it can renew at 4 or 5. At 5
the marker maintains that state. The same argument
should give a second pair at 6 and 7. Delay the
first pair until 5 and the second until 7 in
a silent slot. Try choosing **which group to
release** by clearing just one marker, with both
offers disabled. Without the silence an early
loss returning at 5 might see a new pulse at 6.

A separated pair of decisions requires actual gaps
in the drives. Test the tempting change back to
consecutive eligibility ticks. Also try interrupting
one renewal and compare a one-tick displacement
of a whole group of private TX sources. An accepted
packet need not detect these errors.

## Why this operation?

1. **Handshake.** A is a willing first endpoint
   and B is a willing second. Use D=B and E=A.
   Both are removed if both are eligible and
   willing. With just one volunteer, leave it
   available. The first decision must use the
   same starting set as the second. Repeat with a
   different pair per slot for an ordered matching
   on any graph. No participant can take two
   jobs. Each accepted edge should leave its own
   date at *both* endpoints. Read this directly
   from their detector balances.
2. **One bit of group state.** Use the same rule
   on disjoint sets of volunteers. Both sets go
   quiet when both have a member. The union stays
   represented exactly when just one is present.
   This should implement XOR on group presence
   without collecting the values. Combine recursively
   and compare with the existing [streamed XOR](collective-logic.md).
3. **A policy on the matching.** A counter with
   eligibility at 4 and 6 tests the bus **high**.
   A stride of four cannot accept both ticks. It
   counts one iff at least one side was absent.
   Drain at fixed rate. This makes the number of
   successful handshakes an address for arbitrary
   policy data. Predict the RX sampling time and
   check a complete answer. Compare with exporting
   just the two pulse bits to the host.
4. **Algebra and efficiency.** Seek composition
   by disjoint subsets with specified live states.
   Bound the number of slots needed for cancellation,
   including any temporary storage. Try to disprove
   that one ordinary one-answer slot suffices for
   the same state transition. Price a solution
   with two separate buses too. Count costs at the
   two different rates before claiming a saving.

## Limits

Begin with Lean over the slot table and its wiring.
After the previously scheduled digital comparisons
use [the local limits](collective-protocols.md#initial-allocation).
One host problem at a time. For abstract searches
allow 1.8 million live states per partition and 50
million transitions, 20 minutes CPU per attempt.
Allow 50 million raw time and device updates for
the first guard checks. Decide the source pilots
after checking those predictions. No change to
the candidate and no assertion that board wiring
will meet these timing assumptions.

## How to read the total without reserving a second bus

The relay drain made an unexpectedly good clock.
Use the following alignment. T is the end of a
single 12-tick blank after n instructions. S goes
high and stays high at T. B has **no marker** until
the detector drain. Keep Y released until
E = T + 4n + 14, then pull every Y and B low.

The first relay can hit again at T. Its response
can pull B at T+4 and T+5, then T+8 and T+9,
and so on. Its last pulse may be shorter. The
two positions T+2+4k and T+3+4k must **all** be
clear, irrespective of when each relay finishes.
Assume no restart and released relay idles.

At another device use the same high-high guard
with stride four. Input X is a second shared
TX strobe, high only at 4 and 6 of active slots.
Now B is its data. At most one of those two tests
can succeed. It charges once if at least one offer
was missing. In the blank X stays low. Raise X at
T+2. If m pairs succeeded, this meter still has
m+1 credits. At T+2+4m it can always take the
last hit. Expect a stop at T+6+4m and its pin
change visible at T+7+4m. No delay for the
longest relay drain. Feed that pin to an RX with
an independent table on its other input.

An optional mask selects just 4 or just 6 on
each X strobe. The contribution to m then becomes
just that side's presence. Select neither for a
constant one. Multiple observers can choose their
own combinations. The counter and table are
extra devices and X costs an additional stream.
This is a bounded family of measurements.
The phase argument says where to take them.

[Slot tables](../../Pinwheel/Collective/DuplexPulse.lean),
[contacts](../../Pinwheel/Collective/DuplexWire.lean)
and [the packet proof](../../Pinwheel/Collective/DuplexClear.lean)
now give both votes, both private completion dates
and that schedule of gaps under the Digital Ready
assumptions. The pins can change at every tick.
Each trial still needs to check the two-clock TX
realization and service schedule.

### What the theorem checks

[Duplex.physical](../../Pinwheel/Collective/DuplexPolicy.lean)
now derives both private dates, the public answers
and an RX of an *arbitrary* policy of the masked total.
The derivation uses the Ready transition relation,
including the sampling delay, guard countdown, last
cell, HALT, the RX event and the readback contract
of [Address.report](../../Pinwheel/Collective/AddressExport.lean).
It assumes the guard starts, contact histories,
no early restart, the table drive, the receiver
request and continuing service conditions in those
definitions. In particular it does not derive these
histories from packet uploads.

Place table entry m at **T+6+4m** through T+8+4m.
The last two links (table to RX and counter to RX)
may independently show the current or previous tick
on each sample. The first raw trigger lies in the
last two ticks of that three-tick interval. No such
allowance applies to the feedback wires or to X.
A shift of X can change the selected predicate.

## A separation test

Fix the group, including any extra initially
ineligible members. Start each of three runs with
just A available, just B, or both. Can a *word*
from [the earlier one-vote language](collective-revival.md)
(including blanks) take those to A alone, B alone
and neither, respectively? Compare at a slot
boundary with the same fixed word in all three
runs. Test output eligibility, with the same
positive credit reserve. Ignore private dates
and transcript. In this model an unforced return
from an empty group revives everybody.

Look at the first change of *any* of the three
sets. A blank merges them. If a vote removes
one from the pair, the other endpoint should
be indistinguishable from its singleton. If
both are removed, one of the removed parties
must have been the speaker, hence should also
remove itself when alone. Try to prove that two
of the three images always coincide after such
a change. This leaves open a live auxiliary
member, a second network, changing the encoding
of a state, branching on receipts or a new way
of using the primitives.

### Three distinct outputs force the identity

[Obstruction.frozen](../../Pinwheel/Collective/ObstructionPair.lean)
establishes the stronger claim. For any two members
x,y of any fixed group, if the final live sets from
{x}, {y}, {x,y} are pairwise distinct, each of the
three inputs is unchanged. The proof factors out
the temporal phases using
[Revival.through](../../Pinwheel/Collective/RevivalLive.lean).
After the first collision that theorem rules out
using an earlier or later renewal to split a state
again. It does **not** imply that the private
completion dates agree.

Try an extra initially live member. In the old
language search the exact map on all four starts
∅, A, B, AB with h further live helpers. Project
the result back to A and B. Also ask to reclaim
all helpers live, or leave them all muted.
Run breadth first for h up to two, splitting
larger enumerations when necessary under the
abstract budget above. Verify constructive words
and seek a small invariant or finite certificate
for the lower bounds. Do a separate comparison
if the initial empty case is omitted.

## When does cancellation compute parity?

Use arbitrary masks with both renewal markers always
present. The variable input is the subset of live
ports at a boundary. Allow no other live helpers.
Require the final *presence* bit to be its parity.
Pay for producing the initial state and observing
the final one separately.

One slot is a directed graph on the members.
There is an arrow i → j if i's offer engages
a veto at j. Remove every vertex with an incoming
arrow from the starting set, simultaneously. Loops
are allowed. After a prefix the reachable sets
should be exactly the independent sets of the union
of its graphs. In one direction both ends of any
earlier arrow cannot have survived. In the other
direction the desired set itself passes the prefix
unchanged.

Try to derive all of the following.

* Check all inputs of sizes one, two and three
  only. A loop loses a singleton. An asymmetric
  first conflict on a pair would leave a singleton
  which must survive. If two first conflicts tie
  at the earliest time on a triple, that triple
  can disappear together. Does ruling out these
  cases suffice on every input?
* Price the construction on n live indicators.
  If the first effective slot affects at most one
  pair, discard one endpoint when establishing a
  lower bound on the remaining suffix. Try for
  exactly n−1 slots with arbitrary masks.
* Classify who survives when the parity is odd.
  Earliest conflict takes out two, leaving the
  third. Vary the schedule to program that choice.
  Are the cheapest programs exactly rooted binary
  trees at this interface? Does spending more
  buy non-tree behavior? Compare even programs
  with identical Boolean functions at each cut
  where private clocks reveal a different identity.

Use Lean for the general assertions. For finite
searches retain the previous resource limits. Try
enumerating small cases independently. Include
bad loops, accidental directions and shared
earliest pairs as negative controls.

### What the tests guarantee

The [graph interpretation](../../Pinwheel/Collective/CancelApply.lean)
and [range rule](../../Pinwheel/Collective/CancelGraph.lean)
hold for arbitrary masks with full renewal. Reachable
here means varying the initial set, never the masks.

[Cancel.three](../../Pinwheel/Collective/CancelThree.lean)
proves the first test. On any current set being
tested either there is no arrow, or a pair x,y
interacts in both directions. The latter uses
different offers since no loop is allowed. A
third speaker must use one of those two offers
and causes an incoming arrow to the other member
of the pair. That is the forbidden triple. A
silent member cannot lose either, by reciprocity
of any first conflict. The only loss is exactly
two. Every subset of the survivors was already a
fixed point of that step. Apply the tests again
to that domain.

For the lower bound, keep y in the test domain
and discard just x. All subsets of what remains
are unaffected by this operation. Consequently a
correct program needs at least **n−1** steps.
The fixed tests cover all 4,294,967,296 inputs at
n = 32 with 5,488 nonempty subsets.

[Cancel.classification](../../Pinwheel/Collective/CancelPlan.lean)
proves the equality case for nonempty groups.
Regard a group of alternatives as a block. Test
every choice of one representative per block.
At optimal cost every such choice must produce
a pair immediately. If representatives of two
specific blocks speak, every member of every
other block is silent as those choices vary.
Hence **all** members of the two selected blocks
must serve as speakers in their turn. Every
cross pair removes each other. Either surviving
member in the union could have been tested alone.
Regard the union as a new block and repeat.
This constructs a rooted binary tree with
an allowed order on the internal nodes. The
converse also holds. The
[postorder compiler](../../Pinwheel/Collective/CancelCompiler.lean)
achieves that length on any tree of distinct leaves.
At this interface the live set is empty or contains
an actual input representative. Different orders
of independent interactions can give different
private dates.

### Can extra length buy a different computation?

Test four leaves a,b,c,d. Pair a with b, then a
with c, then b with d. Finally let {a,c} and {b,d}
meet. The first pair in every triple containing
a,b is a,b. But on a,c,d the answer is d while on
b,c,d it is c. A tree would have to treat a and b
interchangeably in those last two triples.

For a larger separation, partition n inputs into
p rows and q columns. Visit their p×q grid of pairs
in alternating directions, turning at the end of
each row. Consecutive cells share an endpoint.
On their triple of endpoints insist on cancelling
the earlier edge. If the order of first conflicts
is forced, **pq distinct slots** are necessary.
Can we do this in exactly pq slots, including all
within-side parities? At the start of a row
try putting *all earlier rows* on the same side
as the first column. In the last row put *all
earlier columns of that row* on the side of that
row. Those additions should cost no extra slot
because each side is already a block of mutually
incompatible survivors.

For p = q = n/2, compare n−1 with n²/4 under the
same clocks, masks and public bit definition. The
only change is the specified identity of the
survivor of certain triples. Try to determine the
largest possible forced chain, and the shortest
schedule for an arbitrary consistent set of
survivor requests. A unit of comparison is a
12-tick slot, not a TX bit. Check separately
whether timing the private clocks gives a route
to an even stronger result.

## A candidate for the exact worst cost

There is a stronger candidate than the rectangular
grid. For n ≥ 2, try for exactly

    C(n,2) − n + 2.

Give a prescription for the *winner* of every
triple of distinct inputs. On a triple its other
pair must be the unique first conflict. This
imposes two strict inequalities between first
conflict times. Try to establish all of these
links, in both directions.

1. A consistent prescription is precisely an
   acyclic system of pair comparisons. Any linear
   extension should implement it by visiting one
   pair at a time. More strongly, the prescription
   should determine the entire surviving set on
   every input. Swapping incomparable edges can
   change the order of disjoint cancellations but
   should never change a survivor.
2. Scan any order of the complete graph **backwards**.
   Keep a spanning forest on the edges seen so
   far. If an edge joins two components it cannot
   be the first edge of any triple. Move all
   such edges to the very end. They form a tree.
   Use its bipartition as the two offers of a
   single slot. Cross pairs that were already
   visited cannot both be alive. This would
   save n−2 slots over separate pairs, for
   *every* attainable prescription.
3. For the lower bound start with any edge.
   Sweep around one endpoint, leaving out a single
   other vertex. Finish that sweep on a neighbor
   of the omitted vertex. The next edge connects
   that neighbor to the omitted vertex. The
   missing side of the resulting triangle is the
   edge just skipped. Continue on the remaining
   n−1 vertices, starting with that new edge.
   The chain includes n−2 edges of the first
   sweep and ends with one edge when n = 2.
   Consecutive edges share an endpoint and
   the closing side is always still pending.
   A triple test forces each strict increase.

Try to prove and construct the worst example.
Measure separate clocks and masks afterwards.
If this works it puts hard limits on how much
more a witness can cost than a bit, in a model
where every instruction has the same small
electrical behavior.

### First controls for the new compilers

Use the one-vote comparison for zero to two helpers
and both empty-set conventions. For synthesis check
all six possible pairs on four members in all 720
orders, including the independently computed
survivor on every input. Try cycles, a one-way
first contact, loops, a simultaneous triple,
truncated policies and selective renewal. Use
separate closed forms and ascending grid sizes to
test the proposed lower bounds. Keep the graph and
clock suites within the initial limits (including
fewer than 50 million guard ticks summed over
devices). Test every marker setting at the raw
clock, a unilateral volunteer, and a bilateral
agreement. Run these checks before wiring a host
trial.

For an end-to-end packet spend one slot to load
the eligible subset, then run a program entirely
of reciprocal commits and a final one-sided probe.
The probe tells whether anyone remains. With X
open for both sides in every slot, the address
counts pairs removed. Twice that count plus the
probe should therefore be the initial Hamming
weight. Let the policy return the parity of the
pair count, i.e. bit one of the weight. Vary the
input in only one place. Check the remaining
identity by the individual detector dates.

## Two-rate trial plan

After the guard checks, run connected source pilots
using the [duplex adapter](../../scripts/collective/duplex_pins.py).
Use the existing bank and fixed quad commands.
Every device receives two words. After the common
cold COMMIT use two fast TX clocks per guard
clock, pre-edge resolution, and independent
service. Date zero below is at slow tick 350.
The table device and RX share the guard rate.

* Try `duplex_small`, `duplex_controls` and
  `duplex_witness` together (17 networks, up
  to 750,000 chip edges per attempt). Include a
  unilateral refusal and a later acceptance.
  Vary each final path over zero or one guard
  clock. Move the marker onto a TX boundary.
  Delay X or the private sources by one guard
  period. Expect a wrong bit for each of the
  latter three cases. Change a single B marker
  to release one side and cause a second match.
  In the witness comparison pin down a,c,d as
  participants in a four-member deployment.
  Equalize the word lengths, expect a versus d
  to remain, the same number of cancellations,
  the same answer at exactly the same time.
* Try `duplex_path` (up to 2.1 million edges).
  Propose neighboring pairs in order on 64
  vertices. Enable vertex zero by changing only
  its initialization. Expect 31 versus 32
  matches, a different receipt for every vertex
  and exactly one data bit changed in the replies.
* Try `duplex_orders` (up to 1.5 million edges).
  Compare 15 and 106 operations on 16 ports plus
  the same setup and readout slots. Change the
  same one initialization bit. Expect the count
  to change from seven to eight. Test the
  short compiler against the hard chain for
  the cost of a richer *selection* rule.

Use the [local limits](collective-protocols.md#initial-allocation).
Keep failed trials, choose fresh tags for retries
and stop on unexplained mismatches. Decide digital
replay after checking the complete source results.
The comparisons count all repeated masks and the
faster service clock. No external hardware trial.

## What the first controls showed

At `c6848b82`, `reciprocal-test-01` passed 13 checks.
All 720 pair orders agreed with their compressed
versions on all 16 four-member inputs. The tests
also exercised every subset at arities one to ten
on tree, chain and regenerated chain examples,
and every rectangle from 1×1 through 7×7.
The tick checks include 2,304 short mask sequences
and the 256 observer selections on four slots,
each with four combinations of final path lags.
See [logical tests](../../test/test_collective_cancellation.py)
and [contact tests](../../test/test_collective_duplex.py).

### Price in the old language

`reciprocal-search-01` exhausted the
[simultaneous image search](../../scripts/collective/handshake_search.py).
Each column below shows minimum slots. The target
refers only to A and B unless the helpers must
return in a specified state. A dash means unreachable
in the finite closure. All additional members are
initially live. The search uses exactly the listed
ports.

| Initially live helpers | Test ∅ too | Reachable states | Ignore helpers | Leave muted | Leave live |
| ---: | :---: | ---: | ---: | ---: | ---: |
| 0 | yes | 102 | — | — | — |
| 0 | no | 29 | — | — | — |
| 1 | yes | 1,541 | — | — | — |
| 1 | no | 470 | 5 | 5 | 6 |
| 2 | yes | 55,540 | 4 | 4 | 7 |
| 2 | no | 3,886 | 4 | 4 | 6 |

For example label two helpers H and J. In one-vote
notation each step drops the target on hearing *any*
source. Run A → H, H → J, B → {A,H}, {H,J} → {B,H,J}.
From ∅,A,B,AB plus both helpers, this gives
∅,A,B,∅ with both helpers spent. H first stores
the complement of A. Next J stores A.
The third step withdraws A if B was present. It
also clears H in that case. The last step can
therefore withdraw B if A was present, then clear
the remaining helpers. These are host search
minima with a separate check of every returned
word in the three-phase transition model. The
new operation uses one slot, without a live
helper. It pays for two faster timing streams
and uses a different renewal waveform.

### Joined pilot

`reciprocal-guards-01` checked the adverse offsets.
`reciprocal-source-01` at the same commit ran all
17 short connected sessions in 27.325 s (578,611
chip edges). The tables below use **guard ticks
from the first slot**, not host clocks from reset.
Each bilateral detector date changes from 58 to
46 when both parties volunteer. Both must reach
46 together.

| Volunteers | Relay dates | Detector dates | RX raw tick | RX |
| --- | --- | --- | ---: | ---: |
| None | 32,32 | 58,58 | 31 | 0 |
| A | 28,32 | 58,58 | 31 | 0 |
| B | 32,28 | 58,58 | 31 | 0 |
| A and B | 28,28 | 46,46 | 35 | 1 |

One tick on either final path, or both, preserved
the unilateral answer. A marker delay of two
read the released boundary at tick 33 instead.
Delaying X by two fast clocks changed the
unilateral answer to one at tick 36. Delaying
the private Y sources by the same amount changed
the bilateral answer to zero at tick 31. The
packets all succeeded. Separately, one change to
the first renewal marker in the third slot released
one earlier endpoint to accept a second partner.
The address changed from one to two and RX moved
from tick 71 to 75.

In the equal-cost four-member identity comparison
only a,c,d were available. Under the tree, c and
d paired. Under the non-tree rule, a and c paired.
Each used 396 TX bits, 2,031 elapsed guard clocks
through release and the same RX bit one at tick 95.
The detector dates were respectively 198,126,150,150
and 150,126,150,198. Thus the latest private
completion selected a versus d.

### One change chooses a different partner at every port

`reciprocal-source-02` took 64.351 s. Each path
case has 64 private sources, 64 relays, 64
detectors and six shared devices. Take slot
zero to load availability, then slots 1 through
63 for the consecutive pairs of vertices. The
first contract is (0,1). In a sustained pair
program with bilateral offers, slot k inhibits
the endpoints from k to the end. Each loses
n−k+1 of n+1 credits, so the detector date is
E+12k+4. Sentinel n means no commitment and
zero means absent at initialization.

| Initial vertex zero | First eight decoded receipts | Final four | Accepted | RX raw tick after install | RX |
| --- | --- | --- | ---: | ---: | ---: |
| Off | 0,2,2,4,4,6,6,8 | 60,62,62,64 | 31 | 1,261 | 1 |
| On | 1,1,3,3,5,5,7,7 | 61,61,63,63 | 32 | 1,265 | 0 |

The two transcripts differ in one private
EXCHANGE64 data bit and its checksum. Of 999
runtime replies only the RX bit and its checksum
differ. All 64 local receipts changed as well.
Read a receipt at its own pins with a host timer.
The reported reply packets do not carry those
timestamps.

Each trial cost 919,263 chip edges, 34,970 TX
bits, 1,593 commands, 392,094 total transaction
clocks across both rates, and 3,655 elapsed guard
ticks through release (7,310 fast ticks). It
needed 198 devices with separate host ports. The
known path itself is cheap to specify. This is a
demonstration of local agreements and a shared
test of their total, with no runtime rescheduling.

### The same population, two selection rules

`reciprocal-source-03` ran in 36.077 s. Both
programs count cancellations on 16 members.
On 15 available inputs (all but number zero)
the tree selects member one, while the chain
selects member 14. The RX bit is one for seven
cancellations, then zero for eight after flipping
one initialization bit. The new input leaves
neither an owner nor an unmatched request.

| Per run, 54 devices | Binary tree | Forced order |
| --- | ---: | ---: |
| Cancellation instructions | 15 | 106 |
| Total active slots | 17 | 108 |
| TX bits | 2,767 | 16,326 |
| Commands | 328 | 534 |
| RX ticks from installation | 601 or 605 | 1,693 or 1,697 |
| Elapsed guard ticks through release | 2,339 | 4,887 |
| Individual chip edges | 156,763 | 342,767 |

There is no reason to pay for the chain just
to compute the count. The selection rule is
what changes. These two examples alone do not
establish optimality for either identity.

### Replay decision

At a clean commit run `duplex_small duplex_controls
duplex_witness duplex_path duplex_orders`. Predict
23 sessions and 3,416,197 chip edges. Allow 3.5
million chip edges per digital model and per
regenerated connected source under the
[existing comparison rules](collective-arbitration.md#replay-decision).
Keep the priority case for separate replay.
Require trace
`d7c41eee5e7aab1b2d8cf74aa141f8de92022bb0bac4d65011320fa887aef231`
and the same results as all three pilots outside
source flags and grouping metadata.

### Decision on the witness cost

The [exact bound holds](collective-survivors.md).
Triple choices determine a parity program's
survivors on every attendance. Keeping the
identity can raise the minimum from n−1 to
1+(n−1)(n−2)/2. For 16 members these are
exactly the lengths of the two trial programs.
Keep both compilers. The tree suffices when
only the count or the presence matters.

## What equal dates certify

The target allocation is the familiar ordered
[greedy maximal matching](https://www.cs.cmu.edu/~guyb/papers/BFS12.pdf#page=1)
on those edges for which both parties consent.
An earlier proposal takes precedence. No claim
of maximum cardinality or welfare. The
[implementation](../../scripts/collective/agreements.py)
uses an initialization slot followed by one
two-offer slot per edge. Absence, refusal,
previous commitments and repeated proposals
all matter. A local receiver who knows the
queue can recover its own partner by timing
one completion.

For L slots including initialization and a
particular participating port i, put d(i) in
the range 0 through L. This is the index
encoded by a detector HALT fetch at E+12d(i)+4.
[Cancel.matching](../../Pinwheel/Collective/CancelCommit.lean)
links the ordered matching to actual guard
transitions under the same [fixture](../../Pinwheel/Collective/CancelPhysical.lean)
as the witness program.

* d(i) = 0 exactly for an absent port.
* d(i) = L exactly for a member left free.
* For distinct i,j, [they are partners](../../Pinwheel/Collective/CancelPartners.lean)
  **iff** 0 < d(i) = d(j) < L. A date strictly
  between the sentinels belongs to just those
  two endpoints if that proposal was accepted
  and belongs to no one otherwise.
* The shared meter addresses the number of
  accepted pairs. Twice that number plus the
  free members recovers the initial attendance.
  No offered, mutually willing pair remains
  among the free members.

For instance, if a,b,c,d are all willing and the
proposal order is bc,ab,cd, only b,c pair. With
order ab,bc,cd both ab and cd pair. In the
first run a,d share the final date without
having committed to each other. This is why
an equal date alone cannot serve as evidence.
The [missed renewal](#joined-pilot) explains
why persistence of the private states is
another real premise. These receipts assume
the timing contracts and an honest source of
the local pin traces.

## Both digital replays

`reciprocal-01` ran at clean `91412211` in
1,401.750 s. All 23 sessions matched. Each
digital cut used 3,416,197 device edges from
reset, including service, the reserved credits
and shutdown. The simultaneous source trace
matches the [prior prediction](#replay-decision).
Both result sets are byte-identical per suite.
Their common digest is
`4986b4c8ec2bbbdaa415190b8c0eec33b02bfdbc0de7cf6ce261926703336f32`.
Each field matches the three source pilots
apart from replay markers and partitioning.
That includes the induced failures and the
64 changed private receipts.

Keep the public records and the pilot JSON in
`build/collective`. The 198-device example
used timed input replay and checked resolution
of all outputs in software. Real wire loading
and phase margin remain unmeasured.
