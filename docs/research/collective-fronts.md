# How much state does a distributed timetable need?

[The route compiler](collective-catalan.md#timetable-version)
widens h time labels to an odd width k ≥ h+B to permit delays
through B. Test whether a smaller guard can compute exactly the
same result by taking more time. Start at `fb22cf48` with the
one-guard alphabet and network contract unchanged. Keep the
same arrival labels, data distribution, simultaneous minimum,
one block per leg, public maximum delay, reception of the
winning time path and reference speed. A length n block must
take b+i to b+n−B+F(i) for **every** 0 ≤ i < h. Take 1 ≤ B < h.
Assume F is nondecreasing and i ≤ F(i) ≤ min(h−1,i+B).
Minimize n at a given width and input origin. Then vary k
and charge all the physical slots in a route. Compare the full
reference implementation as well as a sparse and a dense baseline.

## Hypothesis

Program the identity arrival function first. Each of its h
trajectories waits B times. They must stay distinct because
their final positions are distinct modulo k. For a different
profile F, leave denied just the first B+i−F(i) waits of
trajectory i. Everything else is open. If those requests can
be made independently, then anonymous wire resolution takes
the union of prefixes and computes the earliest arrival.
A tentative argument is that another trajectory could stop
a released one only if a later input offered an earlier time.
Test this over the seam as well.

With 0 < h < k, write g=k−h and let M count the waiting
positions per turn. Number the waits in order, starting at
zero for the first position at or after b. Try assigning the
l-th wait of trajectory i (both zero-based) to the position
with index

```text
i + floor(l/g) max(0,h−M).
```

The date of a wait at p is p−b−i+l. Compare its last date
plus one with the true minimum. The h=k and M=0 cases need
separate attention. Seek an impossibility theorem that allows
arbitrary open-loop sender codes with this timing reference.
Check the cost of changing that reference.

## Work and evidence limits

Use the [private functions](collective-catalan.md#evidence-plan)
budget for search and proof, in fresh attempts. Compare small
partitions against exhaustive play, including arbitrary available
phases. Check profiles, pairs and multi-leg composition with the
existing oracle. Compare scaling at larger widths before choosing
examples. Use the same guard-03 digital test procedure for a
fresh suite of at most two million edges per model, with one
job and at most four concurrent simulators, after source agreement.
This study changes no candidate hardware or physical assumptions.

### Carry only the delay that matters

For a known deadline, also give each leg a public lower
bound on time spent on a feasible connection. Remove the
cumulative lower bound from the logical time, keeping one
extra label for failure. A late prefix that cannot possibly
finish by the deadline can be reported as unreachable. Check
that all final answers, and all intermediate times and ties
of a successful path, are unchanged. Include impossible
routes and compare the reported time of failure. Hold all
timetables fixed for the eight-provider comparisons and
distinguish reducing the required output from using a better
compiler. Compare the complete public Pinwheel transactions,
including return records. Also count a simple host publication
of raw departures and a serial bit protocol. A public minimum
duration is additional information the original compiler
did not assume.

## Proposed pin comparison

Repeat the original eight-leg timetable and express cancellation
without new lower bounds, at k=17 (186 dates, 1,674 schedule
bits), then with lower bound one per leg at k=5 (29 dates,
87 schedule bits). Require the same arrivals at 8 and 9,
intermediate times and all local witnesses. Include a skewed
run, a prefix too late to finish despite an available service,
a panel of all compressed starting states and a longer chain
of 64 legs with eight alternating providers. The latter has
67 original labels and two feasible excess-delay values plus
failure. Use independent propagation of all reachable times
from raw departures as the oracle.

Also run five-level masked programs through a full panel.
Compare the previous two simultaneous private rules with a
recomputed placement at one and two slots of guaranteed
reserve. Use a maximal set of declared omissions and a
negative control where the omissions are applied to the
old table without recomputing it. A crossing obstruction
is tested at compilation. Keep these cases inside the
combined two million chip-edge limit.

## First comparisons

[Every enabled subset](../../scripts/collective/front_search.py)
was played on small wheels, keeping the vector of waits of all
identity trajectories. None can be merged, or exceed B, on a
successful schedule. A repeated frontier at the same clock
residue certifies impossibility. At widths 2 through 7, every
nonempty set of wait positions, every origin, every h=2,…,k
and every B=1,…,h−1 gave 26,318 cases and 7,960 impossible
ones. The predicted lengths or impossibilities all matched.
Through width 6, 79,366 profiles were replayed. Through width
5 the simultaneous code test covered 102,386 pairs.

### Eight providers

[The connected source comparisons](../../scripts/collective/front_pins.py)
passed. The raw services, arrival sequences and sets of
winning providers matched the previous runs, including after
cancellation. Each provider has one command port working
in parallel with the others. Clocks include boot through
release, using the original host scripts. Commands cover
all nine chips. One bit per provider per slot on X contributes
to a simultaneous decision. The separate G carries the reply.

| Method | k | Dates | Schedule bits per provider | With framing | Commands | Clocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Original](collective-catalan.md#first-results) | 21 | 164 | 1,804 | 1,816 | 517 | 16,513 |
| Identity trajectories | 17 | 186 | 1,674 | 1,684 | 485 | 15,533 |
| With public minima | 5 | 29 | 87 | 91 | 85 | 2,506 |

The first change preserves the whole profile interface. Increasing
the number of dates buys shorter dates. The second assumes a
public lower bound of one time unit on every leg. It carries
only lateness 0, lateness 1 or failure. A separate case had
a first service arriving at 3. The guard could already report
failure then, although the first service was possible. Even
the seven mandatory remaining units would only reach 10, the
unreachable label.

With the reduced interface a panel returned 8,9,10 at starts
0,1,2. A mixed-rate run returned 8. The canceled eight-leg
case stopped four clocks earlier than the express case on
the same runtime schedule, arriving one unit later. A 64-leg
case with an express canceled at leg 29 arrived at 65.
Eight providers transmitted 709 bits each, using 245 commands
across all nine devices and 7,945 clocks. All providers failed
on their own.

The guard still needs a complete stream and a separate return.
On these sparse fixtures one can enumerate the services directly.
The rapid change with a stronger public contract does not
establish a general communication advantage.

## Challenge the coordinate choice

The consecutive-label interface is a restriction. Hold B
and h fixed and use the h even positions as the labels on
k=2h−1. Give each layer 2B dates. A trajectory waits for
2(B+i−F(i)) at its own even position before running at full
speed. Try keeping every odd-numbered date (zero-based)
closed, even on paths that have already left. Check whether
this uses a single variable bit per threshold. Seek a matching
bound for repeated blocks with fixed or changing coordinates.
Compare latency and total bits, especially for small B.

More generally take any strictly ordered reference trajectories
that stay distinct around the phase cycle. For ordered targets
in the cone from that reference to maximal motion, try releasing
each reference at the first date where even full speed could
only just reach its requested final position. Determine when
this one reference suffices to compile the entire interval of
private maps. Charge both the width and the total transmission.
Use the same proof, search and pin budgets.

## Why one reference suffices

[The construction](../../Pinwheel/Collective/Front.lean)
works on any ordered family of reference trajectories p(t,i).
They have to be distinct within a period at each t. They can
move by zero or one, waiting only where permitted. Take any
ordered target y with span at most k and

```text
p(n,i) ≤ y(i) ≤ p(0,i)+n.
```

Keep a denial at date t precisely if some reference waits
there and p(t,i) > y(i)−n+t. The actual trajectory is

```text
max(p(t,i), y(i)−n+t).
```

While the reference is ahead of the second term it is followed
exactly. Earlier and later references cannot intervene, since
all reference positions are distinct modulo k. Once the
second term catches up, move at full speed. A later active
hold must lie strictly above this term by order of the targets,
and less than one period away by order of the references.
An earlier active hold is strictly below it by order of the
references, and less than one period away by the span of the
targets and the strict hold test. Thus no active hold can
interfere even around the seam.

[Group](../../Pinwheel/Collective/FrontGroup.lean) connects a
pointwise best target to the Boolean calendars of a group
whose members each form their own denials. In the specific
[timetable family](../../Pinwheel/Collective/FrontIdentity.lean)
the slowest arrival *in physical position* corresponds to
zero logical delay. Its h reference trajectories wait B
times each. Their first B+i−F(i) waits survive in the local
encoding. A joint transmission takes the longest prefix,
hence the earliest logical time.

[Trace](../../Pinwheel/Collective/FrontTrace.lean) proves the
converse for h ≤ k. Any code serving that family must serve
the identity. In its program the reference starts cannot
meet even modulo a period since their final phases differ.
The order around the circle follows by applying the monotone
periodic suffix to each pair. Thus existence of a program for
identity is exactly the test for the entire family. The argument
applies to any fixed alignment and length, without a restriction
on the way that initial program was found.

### Change coordinates between layers

Let P and Q be strictly increasing integer sequences,
P(i+h)=P(i)+k and Q(i+h)=Q(i)+k. Try a block starting
at P(i) and ending at Q(F(i)). First check whether the
identity P(i)→Q(i) transports without collisions, then
check Q(min(h−1,i+B)) ≤ P(i)+n. The second condition
is a pure speed limit. For the first, extend the bound from
[ordered lifts](collective-synthesis.md#exact-interval)
to the active labels alone. Try requiring Q(j) ≤ P(j)+n
for every j, with

```text
W(Q(j)+1)−W(P(i)) ≤ j−i  implies  n ≤ Q(j)−P(i)−(j−i)
```

for every i ≤ j across all turns. Seek a finite test, constructive
compiler and optimal fixed and changing coordinates. Compare
with direct action search and with two-date spacing. Keep
physical endpoint and preamble costs separate.

### The two extreme profiles decide the family

This test is [necessary](../../Pinwheel/Collective/FrontLayout.lean)
and [sufficient](../../Pinwheel/Collective/FrontCarry.lean)
(`universal_iff`). Use any periodic pattern of possible waits,
including none. The proof needs no bound on the length, no
coprimality and no particular spacing. It works on the integer
cover, where a full turn counts as a different output.

For necessity, take a word realizing identity and consider
its action on **every** phase. There must be at least j−i
strict increases between P(i) and P(j), since it separates
these labels. Apply the [slow bound](collective-synthesis.md#exact-interval)
to this full action. Its premise only gets easier with more
increases, and its conclusion gets stronger. The other extreme,
the latest possible arrival, gives the speed limit.

For sufficiency, at date t take the largest x for which there
exists i ≤ j with

```text
x ≤ P(i)+(j−i)+t,     W(x)−W(P(i)) ≤ j−i.
```

Call this X(t,j). Taking i=j gives at least P(j). Taking any
i gives at most P(j)+t. The two inequalities imply that X
moves by zero or one, must advance at a forced position,
and separates j from the next label. The slow test gives
X(n,j) ≤ Q(j). Take the maximum with Q(j)−n+t so every
reference gets to its destination in time. This produces
the required separated lines. The speed test places every
other target in the cone above those lines. Each provider
can now compute its own calendar from its own profile.

[Transfer and Plan](../../Pinwheel/Collective/FrontChain.lean)
give the composition rule. Adjacent placements must agree,
but widths of logical gaps, maximum delays and durations may
vary by leg. Lengths add. For a journey starting at P(i)+zk,
the aggregate reaches Q(j)+zk where j is attainable and
earliest among all paths, including paths that wait or
switch providers. The agreement holds for every prefix as
read from any provider's receive ledger, under the same
[network hypotheses](../../Pinwheel/Collective/BookingNet.lean)
as before. This proof covers the mathematical calendar.
The Python compiler and full chip replay remain separate checks.

### Replay on the frozen guard

```sh
PYTHONPATH=scripts python3.12 -B -m collective.front_search
python3.12 -B -m unittest test.test_collective_fronts
python3.12 -B scripts/check-collective.py --tag "$NEW_TAG" \
    --suite masked --suite deadlines \
    --netlist "$GUARD_NETLIST" --models "$IHP_MODELS"
```

Use [the same tool setup](collective-booking.md#repeating-the-pin-comparisons).
The four omission and eight timetable runs gave identical
RTL and functional gate summaries. All source trace hashes
matched. See the [receipt](journal.md#timetable-and-repair-replay-december-30).
This covers the concrete consecutive layouts and repairs.
It does not qualify timing on a board.

### Minimizing the full stream

For an odd-width guard, try optimizing the entire chain. Measure
both dates and data slots (dates times m). Allow h distinct
ordered labels at arbitrary physical phases. Start by comparing
one block with a repeated fixed placement and with cycles of
different placements. Require every layer to work for every
profile, every legal start and every choice of adjacent blocks.
Compare direct play, the interval tests and an independent
recurrence on identity trajectories. Try a finite graph modulo
a common turn at a boundary and keep an explicit account of the
turns when decoding. Test whether minima at individual blocks
can be combined. Use the same budgets, partitioning searches
before the live map limit. Require a lower bound as well as
a matching schedule for optimality claims.

### How much private data has to change?

Changing coordinates may spread two adjacent logical values
over several physical phases. This makes the original
reference compiler test the same comparison more than once.
Try granting a wait's release only if its remaining full-speed
destination is an actual label and the profile reaches that
label. Close the other waits permanently. Check all positions
through the seam and bound the number of variable slots.
Compare with encoders whose local-to-wire maps preserve
pointwise minima and with arbitrary anonymous one-round
encoders on binary slots for large groups. Distinguish
private comparisons, raw data slots, host messages and
completion time.

## How to check the length

[Motion](../../Pinwheel/Collective/FrontMotion.lean)
gives a finite test for any proposed n. Start X at P.
At each date move a label if it cannot wait. Propagate any
resulting collisions forward, maintaining at least one unit
of separation. More precisely, with A(x) = x if x can wait
and x+1 otherwise,

```text
X(t+1,j) = max over j−h < i ≤ j of A(X(t,i))+(j−i).
```

One pass over the preceding period and one over the current
period suffice for all h labels. The theorem `criterion` tests
only h values each for the final X ≤ Q and speed. Restarting
the recurrence at any intermediate placement preserves the
result. Raising any starting positions can only raise future
ones.

### A bound across every choice of coordinates

Let k=2m−1. Consider a start i with i+B < h. For a ≥ 0 with
a(k−h) < B, apply the slow test from label i−ah through
i+B, and the speed test from i. Then

```text
W(P(i)+n+1)−W(P(i)) ≥ 1+B+a(h−m).
```

In particular, h=k>m is impossible for positive B.
Write B+a(h−m) = dm+r with 0 ≤ r < m. An interval of
n+1 positions cannot hold that many waits unless

* n ≥ dk+2r, or
* n = dk+2r−1 and h−B ≤ r.

In the second case P(i) modulo k must be one of the last
r even positions. The extra wait comes from the adjacent
even positions at the seam. There are h−B eligible starts
that have to occupy different phases. See [Width](../../Pinwheel/Collective/FrontWidth.lean).

### Sharp when m=h

With one waitable phase per logical label the shortest
universal duration, even allowing arbitrary changes of
coordinates, is **2B dates if 2B < h and 2B−1 otherwise**.
For the matching construction take the h waitable positions
in order starting at rank h−B, zero-based. The labels whose
maximum advance has length B all cross the seam when
2B ≥ h. In the other case 2B suffices regardless of rotation.
Use the same placement for every leg. Identity stays put,
so the speed test suffices. The theorem
[`spaces.optimal`](../../Pinwheel/Collective/FrontSparse.lean)
includes the lower and upper bounds. An origin away from zero
may require a preamble. The bound counts data dates alone.

### Two different blocks can be cheaper

Use h=6, B=5, k=9, m=5. Alternate these placements.

| Block | Input | Output | Dates |
| --- | --- | --- | ---: |
| A | 8, 9, 10, 11, 12, 13 | 11, 13, 14, 15, 17, 18 | 10 |
| B | 11, 13, 14, 15, 17, 18 | 17, 18, 19, 20, 21, 22 | 11 |

Every pair moves the coordinates one full turn. The logical
arrival advances by the composition of the two joint profiles.
All 132 profiles are supported independently on both legs.

Taking a=1 above gives d=r=1. Ten dates require P(0) ≡ 8
modulo 9. The same wait count must hold by the final
position Q(5), so Q(5)=P(0)+10 at that length.
The next Q(0) lies between P(0)+2 and P(0)+5. Two successive
ten-date blocks are impossible. Every pair requires at least
21 dates. [Panel](../../Pinwheel/Collective/FrontPanel.lean)
checks one identity program and the upper speed limit per
layout. [Pair](../../Pinwheel/Collective/FrontPair.lean)
certifies both programs and the lower bound. The resulting
105 data bits per provider per pair improve on the optimum
108 for m=6. A repeated fixed phase layout at m=5 would
require at least 11 dates each time. This comparison excludes
framing, public setup and decoding. The short period alone
does not make it cheaper for a given finite transaction.

### A different upper limit at every start

Instead of a common B, allow any nondecreasing public cap H
with i ≤ H(i) < h. Check all profiles between identity and H.
Also allow callers to fix some comparisons high using public
lower bounds on a given layout. For instance the earliest
possible output may already be failure for every start after
a public cutoff. For the full interval from identity, seek
a sharp lower bound on the number of variable slots even for
one provider and an arbitrary encoder. Include layouts with
spare phases, fixed choices of both polarities and trajectories
spanning the seam. Compare small cases against direct routing
with variable slots. Use the same search limits.

## How many slots need a private comparison?

[The exact number](collective-planar.md) is Σᵢ (H(i)−i),
including when there is only one sender with arbitrary encoding.
The lower bound uses a planar graph and positroid cells. The
matching compiler releases only at waits from which full speed
would reach a real destination. Its correctness and threshold
bijection are in Lean. The later [direct proof](collective-planar.md#checked-periodic-compiler)
also checks the lower bound by injection into physical slots.

### Three queries to the compiler

[Placements](../../scripts/collective/placements.py) uses
strictly increasing tuples. Keep their absolute values,
including negative positions and full turns. Each query below
uses quadratic many rank comparisons in h. W counts waits
strictly before a position, and stop(c) is the position of
the wait of rank c, with rank zero at the first nonnegative
wait. Let M be the number of waits per turn and g=k−h.
Use at least one possible wait in the Python implementation.

* `lengths` returns the whole duration interval with P and Q
  fixed. The lower end is max(0, maxᵢ(Q(H(i))−P(i))). For
  the upper end take the slow test over j=0,…,h−1 and
  j−h < i ≤ j. Subtracting h from i changes the excess
  W(Q(j)+1)−W(P(i))−(j−i) by M−h, and adds g to the bound.
  Take the first turn where the excess is nonpositive, if any.
* `first` returns the shortest duration for P when Q is
  completely free. Use Q=X(n) from the minimum motion rule.
  This is the least possible Q and so has the easiest speed
  test. For start v with j=H(v), X(n,j) ≤ P(v)+n precisely
  when every i ≤ j with P(i)−i > P(v)−j has
  stop(W(P(i))+j−i) ≤ P(v)+n. This follows by checking
  whether P(v)+n+1 could witness the maximum defining X.
* `nearest` returns a duration and a signed turn count when
  Q is fixed modulo a common number of turns. Write
  d=maxᵢ(Q(H(i))−P(i)). At shift a the shortest possible
  duration is d+ak. Require it to be nonnegative. The slow
  constraint for j needs
  W(Q(j)+1)+aM > W(P(i))+j−i for each i ≤ j with
  P(i)−i > Q(j)−j−d. These lower bounds on a give exactly
  the first feasible shift. Any longer schedule at that
  same shift could only make the slow tests harder.

The last two use the same `critical` calculation. For
i ≤ j with P(i)−i > c, maximize W(P(i))+j−i. On going
back a turn the slack drops by g and the objective rises
by h−M. Only the best eligible turn per residue matters.
A positive gain with zero gap and an eligible i is impossible.

### Independent checks

Run `PYTHONPATH=scripts python3.12 -B -m collective.placement_search`
and `python3.12 -B -m unittest test.test_collective_placements`.
Through k=5 the [search](../../scripts/collective/placement_search.py)
uses every nonempty subset of possible wait phases. It also
tests the even residues at k=6,7. It enumerates all h from
2 to k, all starts modulo turns and all monotone extensive
caps. Direct subset play through k+1 dates tests the proposed
interval on both reachable and unreachable endpoints, minimum
motion, earliest feasible times and placements up to a common
turn. Longer predictions are checked against the fixed-endpoint
criterion and by playing the resulting free-endpoint programs.
It checked 790,304 fixed duration and endpoint combinations,
1,491,802 comparisons with prescribed output phases, 371,214
single profiles and 592,200 pairs. Pairs cover k through 5.

### A more general layout question

Next allow each date and residue to be fixed advance, fixed
hold or variable, independently. Keep the ordered boundary
placements. Test whether the existence of disjoint paths for
each increasing partial assignment implies a common threshold
encoder. Include both arbitrary upper limits and uniform
shifts, spare phases, seams and known omissions. Compare against
all switch settings and, on small cases, all assignments of
thresholds and constants. A failure could separate individual
programming from simultaneous private computation. Keep the
same per-partition limits.

[All three tests agree](collective-planar.md#when-the-public-schedule-has-holes).
Checking the shifted runs suffices and the same optimum N
is attainable in any feasible set of fixed positions. Even
seven free decisions can be worth [less than three](collective-planar.md#seven-switches-lose-to-three).
