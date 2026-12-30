# Can the meeting of two pulses program every relation?

Opened from `42bcf455` after the
[game calculation](collective-remoteness.md).
There the question is whether all neighbors abstain.
Change only the expected level on the first input of
the same cell. Now it asks whether **any** neighbor acts.
Try composing these tests into a useful programmable
machine using only the present words.

## A distributed path decision

There are d successive crossings. Each participant has
a separate private table of allowed pairs for each crossing.
An edge can be used only if everyone permits that edge.
Is there a complete route from any starting vertex to
any final vertex? Crossing i must end where crossing i+1
starts. Merely checking that each pair of tables has
some usable edge at each crossing can return a false yes.
Intersecting local reachability sets can make the same
mistake, since the witnesses may differ. We want the
**same path** at every participant.

Charge each controller for its padded input, all hardware
including timing sources and a fixed simultaneous port
per device. Keep host actions independent of receive data
after launch. Return a common answer through ordinary RX.
Seek both a single-port-per-direction design and a wider
one with a measurable trade between material and elapsed
time. No privacy guarantee. Intermediate state and time
of failure may be visible.

## Building an edge

* One state bus per vertex. A low means active. A copy of
  the seven-clock guard tests for low on the tail bus and
  high on the clock of its label. Its sink pulse on the
  destination bus represents traversal one step later.
  All paths arriving there merge. A pulse has three copies
  which can target separate buses. Try a return bus that
  reports if any path survives. Predict the entire set at
  every step and the number of firings on every edge.
  Distinguish these from the multiplicity of paths.
* On each label clock tie the leading duplex transmitter's
  strobe to every provider's data pin for that label.
  The conjunction should suppress just the unauthorized
  edges. Use the [same](collective-remoteness.md#from-public-pins-to-game-values)
  synchronous clock model and launch offsets. Use N
  data strobes at period eight. Allow up to four clocks
  of state delay, one clock on a separate RX reader,
  and up to six clocks of secondary permission delay.
  Check physical net sharing including the returns.
* With no live paths this system cannot drain itself.
  Try **one** additional slot with the leader driving zero
  and other providers driving one. RX records the last
  update here. Start one unguarded constant sink per
  three state buses at first+8N−2. The last RX sample
  should precede it by one tick. Test if every guard can
  then finish on idle release of its label clock. With
  N+1 credits and H data firings expect BUSY to fall at
  first+8N+6+7(N−H). Check failing delays and cases with
  all paths extinguished. The unguarded command schedule
  must not depend on a provider's choice.

The state rule is the usual NFA transition in Boolean
algebra. For context see the in-memory automata model in
[eAP §2](https://www.cs.ucr.edu/~elaheh/papers/MICRO19_eAP.pdf#page=3).
The experiment here is in folding that interaction in
time on fixed wires, including actual programming and
readout costs.

## A relation from two rings

Rotate A of length p and B of length q, with p and q
coprime. Initially load a subset of A and leave B empty.
A stationary bridge at the two heads sees the pairs
(j mod p, j mod q). At step j it is enabled by a new
joint bit and adds a copy of that A entry into that B
entry as both rotate. At the last step suppress only the
source rotation. Hypothesis after pq steps, with no
decisions between steps,

```text
(x, ∅)  →  (∅, x R)  →  (x R S, ∅)  →  …
```

Here R and S can be **any** successive rectangular
Boolean matrices. The second bridge goes the other way
and carries data on alternate crossings. Program each
entry only once. On each crossing use one meaningful
bit per matrix entry per owner. Also pay for inactive
directions, public rotations and any draining.

For L bridges per direction take h = ⌈pq/L⌉. Put each
bridge at offset l h on both rings, 0 ≤ l < L. Thus all
pairs should meet within h steps. Suppress superfluous
contacts. Account for the phase after a crossing,
especially when h divides neither ring length. Test
parallel taps, non-square relations, lost paths, repeated
composition, and a noncoprime trap. Determine how to
recover each result vector from existing return bits,
without pausing or making an extra pass.

This is a different algebraic question from generating
all relations on a *single* bank using a few fixed
matrices. See the discussion of generators and prime
matrices in [Boolean monoids, pp. 21–22](https://pure.manchester.ac.uk/ws/portalfiles/portal/77566055/FULL_TEXT.PDF#page=22).
Here the representation changes at each boundary and
includes an empty work bank. A label may also enable
several elementary transitions simultaneously.

## How much must anyone communicate?

Compare with a deterministic binary conversation.
At each turn the public transcript determines the
speaker. Each can compute freely from private input
and that transcript, with no parallel wires or timing
channel. Give even the last decision to one party.
Seek a bound for arbitrary two-owner layered graphs.

Let C count distinct unions of complete paths, including
the empty union. Removing all edges on no path leaves
the same answer against any second owner. Sending that
pruned subgraph by index costs ⌈log₂ C⌉ bits. Try proving
this optimal even with interaction. Candidate proof over
GF(2) using [Conversation](../../Pinwheel/Collective/Conversation.lean)
and its column bound follows.

1. Expand existence of a jointly permitted path in the
   edge variables. Expect each **nonempty** path union
   as a monomial exactly once. Starting at the last
   crossing, OR expands into all nonempty selections.
   At the previous crossing require reachability of
   every distinct selected tail. This is a product of
   ORs on disjoint incoming edge sets. Repeating should
   uniquely factor each monomial by layers.
2. Vary the second owner's edge masks. Try isolating all
   those monomials in the span of the resulting functions
   of the first owner's choices. The complement adds the
   empty union. Evaluating at path unions in size order
   then gives C triangular pivots. Ask if a common
   public answer costs exactly one further bit.
3. Count C for fully connected layers of alternating
   widths. With very few dead rows or columns possible,
   does the resulting **one-bit** decision still require
   the full number of edges? Look for a case where total
   elapsed pin clocks including boot, clearing, readout
   and release are below that many serial bits.

## Test budget

Use the [local allocation](collective-protocols.md#initial-allocation)
and fresh names. Establish the algebra, small exhaustive
oracles and general Lean components. Limit one main run
at a time, at most two million live cases per partition,
and three million simultaneous source chip edges in the
first comparisons. Pick a replay panel here before running
RTL and frozen guard-03 functional gates. Require all
packets, exact BUSY edges, pre-edge pins, complete dual
wire resolution and the independent mathematical answers.
Keep the comparison honest about parallel costs, limits
and physical assumptions. No layout or entry changes.

### Prior mathematics and scope

The monomial prediction agrees with the classical signed
domination formula for directed networks, reproduced in
[equation 3.2](https://webdoc.sub.gwdg.de/ebook/serien/e/uio_statistical_rr/02-08.pdf#page=8).
There a coherent acyclic path union has coefficient ±1.
Here reduce signs modulo two and ask what the resulting
columns cost in **communication**. The assembly of the
protocol, proofs and measured comparisons is the goal.
No claim to first discovery of the reliability formula,
the Chinese remainder theorem, ring computation or the
abstract automaton.

## First tests and proposed scale

The unguarded clamp does work. At six low clocks, one high,
both enables seven, the START packet issued at s drives all
three outputs at s+92. It holds through s+92+8k inclusive
for k cells. Use k=⌈(4+7N)/8⌉. Clamp the state inputs.
The live union has its own copy and does not need a clamp.
In the final slot only the leader drives zero. This keeps
lagging permission inputs high on idle release. Check both
the BUSY formula above and the return sampled at first+8j+5.
The eight small [pin probes](../../scripts/collective/relation_pins.py)
consume 132,660 source chip edges.

The [compiler](../../scripts/collective/relation_rings.py)
passed 1,312 layouts with p,q from 1 to 8. With a common
divisor g there are g orbits of length pq/g. Every fixed
bridge lies in one. Give each orbit ⌊L/g⌋ available taps,
stagger them by h=⌈(pq/g)/⌊L/g⌋⌉ and suppress overhang.
Drop unused taps. With fewer than g bridges at least one
entry is inaccessible. Even with full use of all L,
some orbit has at most ⌊L/g⌋ bridges. This proves h optimal
for the direct, stationary, simultaneous one-step rotations.
A hypothetical hold on one ring changes the counting model.

Seven source runs of the ring board passed with 465,976
chip edges. Try scaling to **15 and 16 positions, 60
bridges per direction and 24 crossings**. Use two owners
and full initial support. The four-strobe schedule costs
96 updates plus the blank. Keep one independent RX on each
receiving tap, and have both owners monitor the live union.
Use delays 4,6,1 as above. Predict 404 chips and 2,779
total clocks. Check the following strong change of answer.

* All internal positions are even or odd. Start on the
  even side and finish on the odd side. On the joint
  tables forbid exactly the even-to-odd transitions. Split
  responsibility between owners. Expect travel for each
  owner individually and for every proper consecutive
  segment jointly. Expect extinction for the whole trip.
* Restore just one edge at crossing 13. Expect a complete
  joint path. Use the same timing, topology and programs.
  Recover every intermediate set for both runs. Predict
  fewer than three million source chip edges cumulatively
  including the first two panels and the initial clamp.
  No RTL or gate conclusion until the separate comparison.

[The count](../../scripts/collective/path_cost.py)
predicts 5,760 bits for a binary conversation even if
only one owner must know the answer. This is a **worst
case** comparison over all tables of these dimensions.
The two exhibited instances alone have no such bound.

### Replay panel

Both large source examples passed. The final RX bits of
the two rotation sources agree with extinction or success.
The last 15-wide sets are respectively empty and full.
The intervening 16-wide set just after the single bit
change becomes `1110101010101010` instead of
`1010101010101010`. One step of matrix multiplication
later every position is reachable.

Take `paths`, `path_controls`, `crossings` and
`crossing_large` to RTL and guard-03 functional gates.
Allow three million chip edges on each model, four
simulator processes at most, and a single main runner.
Expect 2,844,068 edges per model matching all 17 source
sessions. Include these controls in the comparison.

* An empty one-state system and a live one should both
  settle. Suppress a private permission in the middle of
  a 64-step alternation. After extinction no further gate
  should fire until clearing.
* In the split and rejoin example the activation numbers
  should be 3,3,3,2,3. The four distinct paths in the
  last cycle still light just one wire. At a seven-clock
  permission delay expect the fourth count to change to
  3 with **every** state reply intact. At five clocks of
  state delay expect just one spurious activation. At
  two clocks of read delay expect no reported activity
  even though all activation counts are correct.
* Check all intermediate vectors for five 5×6 or 6×5
  crossings with one lane, seven rectangular crossings
  with lane overhang, and four crossings with a common
  factor two. Include a single seed with three owners.
* Check the full 404-port experiment at the stated
  maximum delays. Require identical programs, nets,
  elapsed time and command counts across the pair.
  One altered permission must reach every destination.

## The exact price of an ordinary conversation

For arbitrary positive layer widths and at least one
crossing, let C be the number of distinct unions of
complete paths, including the empty union. Each owner
may choose **any** subset of all potential edges.
For two owners the exact worst-case costs are

| Who must learn if there is a path? | Binary bits |
|---|---:|
| Requester | ⌈log₂ C⌉ |
| Both, including by local decoding | ⌈log₂ C⌉+1 |

[Book.optimal](../../Pinwheel/Collective/CrossingSend.lean)
and [Book.both](../../Pinwheel/Collective/CrossingLocal.lean)
prove these formulas for C>1. With no possible path the
answer is free. Every internal vertex of the conversation
tree chooses the sender by the transcript. The value of
the next bit may depend on everything known by the
sender. Timing, simultaneous resolution, speaker identity
outside that tree, silence, and clocks are unavailable
as extra channels.

### Upper bound

The support of a layer consists of the positions incident
to one of its edges. A nonempty stack of tables is a path
union exactly when at every internal layer the **arriving**
support of one table equals the **departing** support of
the next. Every edge then extends to a complete path by
walking back and forward. The empty union has empty
supports throughout. This is `Core` in
[Layers](../../Pinwheel/Collective/CrossingLayers.lean).

[Trim](../../Pinwheel/Collective/CrossingTrim.lean)
deletes the edges of one owner's tables that can never
take part. It proves the resulting core is the largest
one under that owner's permissions and works against any
other owner. The sender transmits the index of this core
least significant bit first. The requester solves locally
and, if necessary, sends one answer bit. The finite
enumeration behind this code is a mathematical upper
bound. For large shapes with no bit saving one can simply
transmit the unpruned tables.

### Lower bound

The useful functions on one owner's inputs are
containment tests. Fix a nonempty core and test if
**all** its edges are present. This test belongs to the
XOR span of the yes-answer columns obtained by varying
the other owner's input. To see it, write the last step
as an OR of successful arrivals. An individual term is
one permitted edge AND reachability of its tail.

[Span](../../Pinwheel/Collective/CrossingSpan.lean) uses
`a AND b = a XOR b XOR (a OR b)`. From all sub-ORs of a
chosen nonempty set we can generate its conjunction.
Thus one can insist on *every* chosen last edge. This
requires reaching all their distinct tails. The incoming
edges at each required position in the preceding layer
are now another independently maskable OR. Repeat this
step. The core condition is precisely what supplies
the nonempty groups and demands all selected edges in
the preceding layer. No products of arbitrary columns
are assumed to be in the span.

Testing no path instead also gives the constant one
column by denying every edge. It therefore spans the
empty containment test too. [Rank](../../Pinwheel/Collective/CrossingRank.lean)
checks independence by removing one extremal core at a
time. Equivalently, evaluate the tests on the cores
ordered by inclusion. The result is triangular with
ones on its diagonal. Hence no needs at least C columns
in a basis, yes at least C−1. Related ideas appear in
the signed domination result above and the real-rank
identity for AND functions in
[Claim 4.1](https://arxiv.org/pdf/2010.08994#page=13).
The Lean argument works directly over Bool.

For the requester, at most one function per leaf spans
the no columns. For two decoders, each reachable leaf
is a rectangle. The first party's answer on its rows
must agree with the second party's answer on every one
of its columns. Thus that leaf has a constant value and
can contribute to only one basis. [Dialog](../../Pinwheel/Collective/CrossingDialog.lean)
and [Local](../../Pinwheel/Collective/CrossingLocal.lean)
give the bound 2C−1 on the total number of leaves.
Rounding the logarithm gives exactly one more bit.

### Why 5,760 bits here?

[Enumeration](../../Pinwheel/Collective/CrossingEnum.lean)
and [Count](../../Pinwheel/Collective/CrossingCount.lean)
work with finite lists in Lean's standard library.
For a p by q table, take the bad tables missing a given
row. Refilling that row in all 2^q ways is injective on
pairs of bad tables and row masks. Do likewise for
columns. Therefore the proportion with no missing row
or column is at least 1−p/2^q−q/2^p. Multiplying the
corresponding integer bounds over layers counts only
cores with full support at every position. In our
experiment that family alone contains more than half
of **all** 2^5760 permission sets.

[Scale](../../Pinwheel/Collective/CrossingScale.lean)
checks the arithmetic and cost. The resulting one-bit
decision needs 5,760 bits in the worst case at one
requester and 5,761 bits if both must know. In contrast,
with widths 2,2,2 the two independent middle positions
each contribute 1+3·3 choices, hence C=100. The costs
are seven and eight bits respectively though each input
has eight bits.

These are comparisons with the whole task. Two particular
schedules differing in just one known place would be
trivial given that promise. Rapid computation of the
private indices, lower bounds with error, asynchronous
costs, and bounds against another network with parallel
links are all separate questions.

## Exact cost on the rings

There are two independent limits on the schedule.

**Geometry.** For positive widths m,n and g=gcd(m,n), L
stationary taps per direction suffice to present every
ordered pair in h simultaneous unit rotations exactly when

```text
                 lcm(m,n) ≤ ⌊L/g⌋ · h.
```

[Orbit](../../Pinwheel/Collective/MeetingOrbit.lean) gives
the bijection between positions and a residue class
modulo g together with a time modulo lcm(m,n). A tap
stays within its class. [Layout](../../Pinwheel/Collective/MeetingLayout.lean)
constructs a schedule meeting each pair once, also from
nonzero starting phases and with directions exchanged.
[Price](../../Pinwheel/Collective/MeetingPrice.lean)
proves necessity by counting the slots in each class
and proves the equivalence. In particular 59 taps cannot
do 15 by 16 in four steps, and 60 cannot do it in three.
A single tap at 4 by 6 fails for *every* duration.

What if we need the answer only? For the direct rectangular
product on every input, concentrate the relation on one
missed pair and start just at its source. [Turn](../../Pinwheel/Collective/MeetingTurn.lean)
proves necessity and sufficiency for this compiler. It
also explains why switching directions needs no gap. The
last source rotation is suppressed, leaving a zero bank.
A destination's value is complete immediately after the
last possible write, even when that write is disabled.
[Read](../../Pinwheel/Collective/MeetingRead.lean) selects
a fixed tap and step for each output using only the geometry.
It can recover the vector before the next crossing destroys it.

**Information.** [Control](../../Pinwheel/Collective/MeetingControl.lean)
defines the two independent programs, their pointwise AND
and the simultaneous rotation and bridge update.
[Stack](../../Pinwheel/Collective/MeetingStack.lean)
proves correctness under concatenation for any number of
pairs of crossings. The next crossing carries the previous
phase forward. In particular `fast` runs exactly the
24-layer decision used in the communication lower bound.

Only one direction is ever used at a time. Encode the OR
of the two bridge permits in one bit per tap. Decode by
AND with the public program for the all-allowed tables,
including the orientation, padding and rotation controls.
[Payload](../../Pinwheel/Collective/MeetingPayload.lean)
proves this reconstruction exact, then proves that
**each** owner needs at least 5,760 input-dependent bits
in the worst case in any fixed-length program supplied
ahead of time. Otherwise an ordinary sender could send
just those bits, and a requester with its own input could
simulate the board. This charges all variable side
information, allows an arbitrary decoder and excludes
any extra private channel. It applies to timing choices
too if encoded in that message.

The panel spends exactly 60×96 such bits per owner.
This is a logical minimum. The two-direction hardware
above still transmits inactive zeros, control and the
blank. The Lean results here concern the synchronous
update, permitting any implementation of it. A pin
implementation must separately justify its clocks,
state and observation windows.

Next try using the clock to distribute this single
information bit between [two directions](collective-turnaround.md)
on a common permission net.

## Checking the synchronous implementation

Carry the relation result down to Ready executions for
the original, simultaneous layout. Try generalizing
[Strobe](../../Pinwheel/Collective/Strobe.lean) to sense
either polarity on pin 0. Keep the obligation to prove
every waiting interval, readout and credit count. Split
the proof at explicit wiring equations with per-driver
delays, taps and separate returns. Require an actual
clamp window and a serviced supply of commands and
TX data. Target the same 4/6/1 delay budget, completion
formula and readback, with the boundary from a logical
program to a physical edge list stated separately.
Use one Lean worker for development and the usual
foundation audit. No change to the engine.

### Results for arbitrary networks

The common [train proof](../../Pinwheel/Collective/StrobeBoard.lean)
now covers both polarities. `0x403c000001c00019` implements
the game veto and `0x402c000001c00019` implements traversal.
One expected bit differs. Both count firings by spending
one credit per match. At edge e let x₀(e) be its initial
sink bit. For each labelled step j we have

```text
x_{j+1}(e) = every owner of this label permits j
             AND some predecessor of e has x_j = 1
H(e)       = sum over j=1..N of x_j(e)
```

[Label](../../Pinwheel/Collective/TransitLabel.lean) uses
duplex Ready executions for the leader's shorted clock
and every additional owner. It checks the independent
six-clock lookback on extra data and the handoff to idle
even on the final blank. [Clamp](../../Pinwheel/Collective/TransitClamp.lean)
checks the actual unguarded stream and a sufficient
number of cells, ⌈(4+7N)/8⌉. The first and last pre-edge
drives and fall follow from the accepted START and the
two installed words.

[Wires](../../Pinwheel/Collective/TransitWires.lean)
composes the controls, incoming OR and separate clamp.
Inputs may see different delays from every state driver,
each at most four. The launch itself gives the initial
vector. [Read](../../Pinwheel/Collective/TransitRead.lean)
proves the falling clock T+8N+6+7(N−H) and its inverse
for any observed BUSY drop in clearing, plus the true
receiver ledger bit for the OR of any wired group,
including the last update. A one-clock return delay
uses exactly the last of the four clocks of lookback.

This is conditional on valid runtime histories, loaded
programs, accepted starts and placement, transmitter
service, final idle without a restart, and the input
equations. A proof with an arbitrary predecessor set
does not allocate pins or prevent two different passive
nets reusing the same driver. The executable layouts
check disjointness independently, resolve all pre-edge
outputs and replay the actual host packets.

### From an owner's tables to a received bit

[Link](../../Pinwheel/Collective/TransitLink.lean) names
the rotation into each position and the two transfers
per tap. Incoming e to outgoing f is a predecessor pair
precisely when e ends at the position f reads.
`Link.tick` derives the simultaneous update from the
set of active transitions. `Link.run` folds this over
any program and preserves the rails after each prefix.
[Code](../../Pinwheel/Collective/TransitCode.lean)
derives that program from the individual controls. The
second owner supplies only bridge bits. The first and
second compilations agree on every public rotation,
including the exact step where one ring is erased.

[Answer](../../Pinwheel/Collective/TransitAnswer.lean)
then gives the main implication. For any covered layout
with positive duration and a positive number of round trips,
if each owner loads the prescribed bits into the indicated
lanes and the circuit and monitor conditions above hold,
the inverted ledger bit captured **during the blank**
equals existence of a joint route. In particular `panel`
identifies strobe index 95's reply (zero based) with the
very decision whose common binary cost is 5,761 bits.
It applies separately to each leader listening to the
union. BUSY timing is unnecessary to recover that bit.

This links the general synchronous program and the Ready
semantics. It does not verify the Python compiler, assert
existence of an execution satisfying all hypotheses for
each host, or quantify installed hardware cost. The
[time-shared board](collective-turnaround.md) changes
both pulse shapes and receiver offsets, so has its own
proof obligations.

## Replay decision

All 17 sessions checked on the simultaneous source, then
on the unchanged RTL and the frozen guard-03 functional
gates. Each digital model matched all **2,844,068 chip
edges** and all per-session reference hashes including
the three out-of-envelope controls. The two 404-chip
cases used 154 passive nets, 23,474 TX bits including
the blank, 3,472 host frames and 2,779 clocks from reset
through release. The input to the final RX is presented
at zero-based cold clock 736+344+8·95+5 = 1,845.
The [journal](journal.md#relation-network-replay-december-30)
identifies the exact input and result digests.

These are checks on partitioned zero-delay replays of
one coupled digital solution with the specified integer
delays. Independent ports and simultaneous launches are
essential cost assumptions. No result here establishes
board-level fanout, a line settling time, a physical
clock rate, or an implementation with a shared host.
