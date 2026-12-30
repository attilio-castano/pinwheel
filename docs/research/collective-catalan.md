# Programming different functions on the same wire

[Timed holds](collective-holds.md) used a public function.
Return to the distributed question. Each participant has a
private rule on a totally ordered set of k levels. Can several
participants apply **all** their rules to an unknown state, then
send it directly into the next round of choices?

## Test and scope

At `e34197c1`, hold the booking setup and guard instruction fixed.
Use functions A with 0 ≤ A(i) ≤ i for 0 ≤ i < k, in nondecreasing
order. These rules form a known algebra. Reverse the order of
the k states to get the extensive transformations with pointwise
maximum in [Gusev and Volkov, Sections 1.1 and 1.2](https://arxiv.org/pdf/2510.05045#page=3).
Here we use pointwise minimum and evaluate compositions in
chronological order. Check these two equations, where E is
the emitted vector of checkpoint bits.

```text
E(min(A,B)) = E(A) AND E(B)
state after E(A) then E(B), from i = B(A(i)).
```

Charge the carry between frames. A fixed-length block advances
a known origin by n, so later encoders must use the correct
origin modulo k. Nobody should have to observe the intermediate
state. Test whether the set of **variable** wire positions
has size k(k−1)/2, and look for a matching lower bound with
precisely stated assumptions on the encoders. Separately count
all symbols, including fixed ones, the final return date, the
ports, commands, repetitions and clock rates.

### Proposed construction

For a frame starting at b, input i means position b+i and
output j means b+n+j. For every 0 ≤ j < i < k impose the clamp
A(i) ≤ j if that condition holds in the private rule. Place
the clamp at the j-th successor of the first waiting position
at or beyond b+i−j, with the zeroth successor the position
itself. Call it p. Veto that position on dates

```text
[p−b−i, p−b−j).
```

Positions are reduced modulo k on emission. The test from
[the universal duration calculation](collective-synthesis.md#how-much-is-a-wait-position-worth)
suggests b=0,n=k−1 for a single frame and n=k for arbitrary
starting alignment. Try fusing the latter into one continuous
transfer. For equal positions with different intervals, take
the union of the denials. Seek a direct permutation of the
threshold tests into the required slots. Check membership in
the interval, agreement for every starting state and whether
the original action decoder remains usable. Look for a
counterexample if the waiting opportunities or the origin
are changed. Examine a larger chain to allow rules that can
increase the state as well.

### Evidence plan

Start with independent finite actions and the executable engine.
Enumerate all rules at small k and all pairs through k=7.
Count distinct slots, check intervals, composition and the exact
number of useful bits. Keep below two million live maps per
partition. Allow larger randomized checks with recorded seeds.
Use the same Lean budget as [synthesis](collective-synthesis.md)
for the general construction. Compare against private messages,
anonymous wired resolution and serial interaction only where
a model and a lower bound support the comparison.

Try a useful multistage problem, including a case where combining
per-sender answers after the fact would fail. Price against direct
transmission and a host calculation. First use simultaneous Lean
source. A separate comparison may then use up to two million chip
edges per model, on unchanged RTL and the zero-delay frozen
guard-03 gates. Keep the existing one-job, four-simulator limit,
fresh tags, checks for input changes and stop on discrepancies.
These experiments use ideal digital inputs and outputs.

### Alignment and cost

Try b=1 for the Boolean alphabet of odd width k. Use two short
frames of k−1 dates, followed by k dates per layer. The origins
are then 1, 0 and k−1 modulo k. This makes the normal start at
physical phase zero mean logical input k−1. Charge the signed turn
in the final decoder. Check optimality when each block has to
serve every rule from every state with a fastest reference. Count
all other input and output phases on a panel. Use RX to inspect
the trajectory of just the zero-phase guard.

Try a routing problem with several providers per step. Each offers
a monotone arrival-time profile. Use the reversed order so a
larger state means an earlier arrival. Minimum gives a worst case.
Also investigate taking the earliest offer and the extent to which
it can avoid broadcasting intermediate choices. Use synthetic
times and no operational routing claims.

### Timetable version

Choose a horizon h of discrete labels 0,…,h−1, with the last
meaning unreachable. On each leg a sender privately supplies
a nondecreasing arrival function F with F(i) ≥ i. Take public
delay bound B=h−1 or smaller when all F(i) ≤ i+B. Place logical
input i at B+i and output F(i) at F(i) on an odd chain of at
least h+B states. Extend outside the encoded input interval with
0 below and h−1 above. The whole rule now decreases. The next
frame must move the input origin back by B to preserve the logical
time computed by this one.

With earliest arrivals and waiting allowed, the best result of
each leg is a sufficient state. Seek a path that must switch
senders. Recover the path of arrival times at each sender from
RX. Each can identify its own matching offers, including ties.
No sender should need to upload a chosen route or see any other
timetable. A fixed choice per layer is allowed. Count both
all transmitted symbols and private variable positions. Include
the cost of the enlarged chain in comparisons and try reducing
it. Explore how much information can be folded into the return.
Do not infer secrecy from distributed execution.

## First results

[The compiler](../../scripts/collective/catalan.py) emitted 104,349
single-rule frames in the [direct checks](../../scripts/collective/catalan_search.py).
For k=2 through 6 these include every nonempty subset of wait
positions and every alignment at the start-only universal
duration. There are additional tests on the even positions at
odd k from 3 to 9. At k=7 all 429 rules were tested in all
184,041 ordered pairs. Including k=3 and 5 gives 185,830 pairs.
Each check tests simultaneous combination and an independently
aligned second execution. The direct threshold permutation
agreed with the literal interval construction on every frame.

Only bases 0 and 1 modulo k admitted k−1 dates in the regular
alphabet. An earlier routing pilot that required only an even
central residue failed for k=13 and b=−6. Radius one contains
only one wait at residues 5,6,7. The two shortest alignments
place the center at one of two consecutive waiting positions
across the seam.

In [the connected source tests](../../scripts/collective/catalan_pins.py),
two providers supplied A=(0,1,1,1,3) and B=(0,0,1,2,2).
Changing when they sent those rules changed the operation.

| Timing | Result at logical starts 0…4 | Local path from 4 | Bits per provider |
| --- | --- | --- | ---: |
| Together | 0 0 1 1 2 | 4 2 | 15 |
| A then B | 0 0 0 0 2 | 4 3 2 | 27 |
| B then A | 0 0 1 1 1 | 4 2 1 | 27 |

The unused sender on each sequential leg issues the identity.
The two providers' individual final functions are identical
between the two sequential runs. The combined answers differ.
Five guards started at staggered times on the same X. Each
sender listened only to the guard starting at physical phase zero.

[The routing application](../../scripts/collective/arrival.py)
uses a single guard for eight legs, eight providers, eleven
time labels and 21 phases. All eight report unreachable on
their own. Together they arrive at time 8, using a different
provider on each leg. Cancel the second express and arrival
moves to 9 using the later offers. In each case the path of
earliest times came back to each sender through RX, after a
single 1,816-bit transmission per provider, 517 commands across
all nine ports and 16,513 clocks from reset through release.
BUSY fell at 15,163 and 15,159 respectively in the runtime
scripts. A later arrival label means more progress and an
earlier stop. The controller performs no intermediate routing.

The eight-leg example permits 8⁸ syntactic choices of providers.
Many choices are infeasible. A centralized dynamic program also
avoids enumerating the choices and the sparse timetable would
be cheap to send. The result is evidence of a distributed
computation with one round of transmission. It gives no speed
advantage against a centralized timetable service.

Other checks cover every ready time for a smaller example, a
missing connection, a shared winning offer, and a two-clock
transfer. In the bounded example, seven labels and the guarantee
of a delay of at most two allow nine phases. Both providers
match the first leg. The final profile is (3,4,5,6,6,6,6),
with 6 denoting unreachable. The return does not break ties.

### Replay

```sh
PYTHONPATH=scripts python3.12 -B -m collective.catalan_search
python3.12 -B -m unittest test.test_collective_catalan
python3.12 -B scripts/check-collective.py --tag "$NEW_TAG" \
    --suite rules_series --suite itineraries \
    --netlist "$GUARD_NETLIST" --models "$IHP_MODELS"
```

Use [the same tool setup](collective-booking.md#repeating-the-pin-comparisons).
Expect 432,724 chip edges per model. Compare the nine full
trace hashes with `catalan-source-02`.

## Why it works

The [functional gate comparison](journal.md#private-functions-on-the-frozen-gates-december-30)
passed for all nine cases, with byte-identical RTL and gate results
and the same trace hashes as the simultaneous source model.
The following proofs address arbitrary frame sizes at the
mathematical level.

### How a clamp acts

[Frame](../../Pinwheel/Collective/Catalan.lean) places each
threshold (i,j) at a legal wait p in [b+i,b+n+j]. If both
indices strictly increase, so must p. Under this condition
[the trajectory proof](../../Pinwheel/Collective/CatalanTrack.lean)
gives exactly b+n+A(i) from b+i.

At date t the trajectory from r is in [b+t,b+t+r].
Every active hold lies in [b+t+1,b+t+k−1]. A match of residues
is therefore a match of integer positions. For a lower bound
consider a hold (i,j) with j < A(r). Its selection requires
A(i) ≤ j, hence i < r. The trajectory from r passes it at
full speed. Anything that could stop r while still moving at
full speed would have to refer to an input at least r, hence
a level strictly greater than j. Its position would have
to be strictly farther away. No selected hold can push the
trajectory below the moving level b+t+A(r).

For the other bound take the hold (r,A(r)), if A(r) < r.
The trajectory can never get beyond the greater of its
position p and b+t+A(r). At p it is stopped as long as this
would matter. At the last date the latter term is at least p.
For A(r)=r the speed limit already suffices.

### Exact alignment test

In the notation of [the duration study](collective-synthesis.md#how-much-is-a-wait-position-worth)
the common origin b works **iff** the interval
[b+k−1−q,b+n+q] contains q+1 waits or more for *every*
q from 0 to k−2. All sizes must work at this same center.
[Placement](../../Pinwheel/Collective/CatalanPlace.lean) proves
sufficiency with the rank W(b+i−j)+j. The position p is the
wait with exactly this cumulative count before it. Increasing
both arguments strictly increases this rank. Necessity applies
to any implementation with the same aligned interface, using
the rule r ↦ max(0,r−(k−1−q)) if the test fails at q.

At the [even checkpoints](../../Pinwheel/Collective/CatalanAlignment.lean)
for odd k ≥ 3, any alignment works with n ≥ k. Length k−1
works exactly at b modulo k equal to 0 or 1. These are the
two sides of the seam. Nothing shorter works. For example,
the constant rule must cover a displacement spread of k−1.

For a continuous chain of d independently complete frames
with the next input origin equal to the preceding output origin,
the least number of dates is

```text
d k − min(2,d).
```

[Series](../../Pinwheel/Collective/CatalanSeries.lean) proves
the bound even if some blocks take more than k dates. Start at
1−k and use up to two short frames and ordinary frames thereafter.
For a lower bound assign a credit of 2 at residue 1, 1 at residue
0 and 0 elsewhere. Every short frame spends one credit. A length
increase above k can replenish at most that many credits.

### One bit for each threshold

Let a=i−j. Use **only** the last date of the interval for
(i,j) if b+a−1 permits waiting, and its first date otherwise.
The slot at that date and position p modulo k carries the single
test A(i)>j. Unassigned slots stay open.

[Cells](../../Pinwheel/Collective/CatalanCells.lean) proves this
gives exactly the same wire image as using every date of every
selected clamp. If a covered date is not the assigned one,
replace j by j+1 in the first case or i by i−1 in the second.
The waiting rank stays the same. The shorter interval is still
selected by monotonicity and covers this date. Repeat. At a
given slot the assigned threshold has the smallest i and the
greatest j among all covering intervals, so it is unique.
Each test is variable since the identity passes it and the
constant zero rule fails it. This explains why there are
k(k−1)/2 variable positions despite all the overlapping holds.

## From one timetable to every receive stream

A [group of senders](../../Pinwheel/Collective/CatalanGroup.lean)
can encode each column independently. With zero senders the
logical result is identity. With one or more, at every input
some sender realizes the minimum. [Stream](../../Pinwheel/Collective/CatalanStream.lean)
relates the joint Boolean vector, including the checkpoint order,
to the word used in the proof. An `Effect` names an input origin,
an output origin, an interval of labels and a map. Two effects
with matching origins compose by appending their columns. Both
the labels and the signed turn of the trajectory are preserved
at the boundary in the appropriate coordinates.

[Arrival](../../Pinwheel/Collective/CatalanArrival.lean) proves the
embedding for any public delay bound B and odd width at least h+B.
[Journey](../../Pinwheel/Collective/CatalanJourney.lean) permits a
different provider on every leg, with any extra nonnegative wait
that stays in range. Each legal path finishes no earlier than
the reported label and a path attaining it exists. The top label
denotes failure and propagates once reached. For each finite
leg result a provider with a matching local offer exists. Ties
require a separate convention if just one provider should act.

The output origin for d legs of total length n is the input
origin plus n−dB. A public layout of one full turn per leg
always exists. Shorter aligned layouts are also allowed.
[Report](../../Pinwheel/Collective/CatalanReport.lean) splits
any compiled route at **any** leg boundary. Every participant
recovers its own optimal prefix answer and the final recovered
value accounts for the guard's BUSY fall within skew D. For
each date, increment at odd stages. At even stage 2i increment
iff the bit in checkpoint i of the following date came back
high in RX. Reading any other guard state is unnecessary.

This last result assumes the [network contract](../../Pinwheel/Collective/BookingNet.lean).
It starts from prepared executions with the stated input service,
capacities, alignment, wiring, launch and drain. It gives a
statement about accepted records. The concrete host transactions
and the correspondence with gate traces are tested separately.
It does not require every word constructed by the abstract
algebra to fit in one hardware transfer.

## Can a shorter code do it?

Hold the initial interval b,…,b+k−1 and the output reference
b+n fixed. Charge a slot if the encoder can change its bit for
some rule. Permit arbitrary deterministic codes with extra
fixed columns, any duration and any set of legal waiting phases.
In particular do not assume that the code is monotone,
homogeneous across participants or preserves meet. Even one
sender must be able to realize every uniform shift
i ↦ max(0,i−d) if it offers the full library. Look for a
lower bound by tracking all distinct outputs of each such shift
through the dates. Try sorting k labels, one adjacent comparison
per adjustable bit. Check that the reduction remains valid
when several positions can change together.

Separately consider a one-shot code that does preserve meet.
Allow any decoder, including a device with no phase restrictions.
Compare the number and identity of the variable positions.
For the restricted timetable library, count the positions that
still vary after the embedding, omitting all fixed approvals
and fixed denials. Investigate what can be traded for reducing
the physical phase count. Use the same proof and finite-search
limits as above. No change to the guard or timing contract.

### Converse test

Sort labels 0,…,k−1 into descending order using the available
cuts, with cuts read left to right within a date. On exchanging
labels x < y at cut r, let j count labels strictly larger than x
to the left of r, and put i=j+x+1. Try A(i)>j at that slot.
Hold all other bits high. Test whether successful sorting alone
suffices for every private map, and whether all the threshold
slots occur exactly once. If so, k uniform shifts should suffice
as a layout test even when the available positions vary by date.
Enumerate cut subsets for small k and independently compare all
shift actions, all short sorting layouts and the previous compiler.
Retain the two million live-state limit per partition.

### The layout test is exact

An optional cut r can lower r to r−1 or do nothing. Let
Q be any fixed sequence of these cuts with 1 ≤ r < k.
Three statements are equivalent.

1. For each d=0,…,k−1 some selection sends each i ≥ d to i−d.
   This allows arbitrary encoders and leaves the other starts free.
2. Apply a compare-exchange at each cut to the list of labels
   0,…,k−1, putting the larger of the adjacent labels on the
   left. The final labels are k−1,…,0.
3. All the monotone maps A with A(i) ≤ i can be programmed
   on Q, with denial bits combining by OR for minimum.

[Waves](../../Pinwheel/Collective/CatalanWaves.lean) and
[Shifts](../../Pinwheel/Collective/CatalanShifts.lean) give
the theorem, with statement 2 expressed using prefix counts.
[Cost](../../Pinwheel/Collective/CatalanCost.lean) proves
there are exactly k(k−1)/2 exchanges in a successful test.
Thus even an encoder serving **one sender** with no requirement
for simultaneous operation needs this many programmable cuts.

The background is classical. See the
[0-Hecke quotient description of the Catalan monoid](https://arxiv.org/pdf/1303.3767#page=3)
and [Pilaud and Santos on sorting networks with contacts](https://arxiv.org/pdf/1103.2731#page=5).
The distinction here is operational. The comparator makes a
placement decision **at compilation**. In the transmitted program
a gate can only lower one input to its neighbor. There is no
physical comparator between pairs of participants. We also
require a common encoding that distributes over wire resolution.

#### Why shifts force sorting

Write H(d,r) for the number of labels ≥ d strictly before
position r. At a comparison across r only this column changes.
[The update](../../Pinwheel/Collective/CatalanSort.lean) is

```text
H'(d,r) = min(H(d,r−1)+1, H(d,r+1)).
```

Consider any program for shift d, keeping just the starts
d,…,k−1. Their trajectories are ordered and can never merge
because their final positions are distinct. At every prefix
there are at most H(d,r) of them strictly to the left of r.
Initially there is equality. At cut r at most one extra
trajectory can fit beyond the first r−1 places and none can
come from beyond r itself. This gives the same upper bound
as the update. At the end the trajectories occupy the first
k−d slots, forcing H(d,r)=min(k−d,r). Do this separately for
every d. The labels are in descending order.

#### How sorting programs a function

On an actual exchange x < y at r set j=H(x+1,r) **before**
the exchange and i=j+x+1. Deny the slot iff A(i) ≤ j.
Open all non-exchanges. For a fixed input u and desired output
v=A(u), take d=u−v. The current logical position s satisfies

```text
H(d,s) = v
```

initially, and [at each subsequent cut](../../Pinwheel/Collective/CatalanCuts.lean).
Only r=s matters. If x < d ≤ y, we have j ≥ v and i ≤ u.
The veto is forced by monotonicity, moving s left by one.
If x ≥ d, then j < v and i ≥ u on an exchange. The veto is
forbidden. If both labels are below d, either decision
preserves the invariant. When sorting is complete v < k−d
forces s=v. To count exchanges, sum the number of larger
labels before each label. This starts at zero, grows by
exactly one per exchange and ends at k(k−1)/2.

This argument concerns the list of cuts. Passing between
that list and simultaneous dates requires the within-date
order and the moving reference given below.

### How many placements?

The complete-layout count 729 for k=5 and four full dates
suggests 3 raised to (k−1)(k−2)/2 for n=k−1. A pilot at
k=4 agreed, but removing two slots already shows dependencies
between neighboring positions. Count by the number of retained
slots and test whether the reliability polynomial factors.
Look for an explanation using a stochastic exchange process or
an existing enumeration of sorting layouts. Check unequal
retention probabilities and the actual even checkpoints
separately. Treat independent erasures before compilation as
a model of available programming positions only. Keep the
same two million live-state and proof budgets.

### Simultaneous dates

At date t relative to the initial origin b list the programmable
positions by **increasing** r in 1,…,k−1 where the physical phase
is (b+t+r) modulo k. [Rows](../../Pinwheel/Collective/CatalanRows.lean)
shows that this order lets an input move left at most once on
one date. In physical coordinates each such move is a wait.
[Tape](../../Pinwheel/Collective/CatalanTape.lean) proves that
the finite cuts serialize these simultaneous decisions, preserving
both the action and simultaneous minimum on the wire.

[Masked](../../Pinwheel/Collective/CatalanMasked.lean) reconstructs
the cut selections of arbitrary legal periodic letters supported
by the mask. It proves the binary calendar implementation, the
test and the lower bound. The mask must contain all possible
vetoes. This is exactly the variable part for a family that can
also perform the identity at full speed, because the identity
moves all k starts on every date and visits every phase.
Every rule in the library keeps the zero level moving, so r=0
can be omitted. No inference about carrying other traffic is
valid for the omitted positions. The comparison charges the
number of variable slots, with the full physical transfer cost
still given by m times the number of dates plus framing.

Run `PYTHONPATH=scripts python3.12 -B -m collective.cut_search`.
[The analyzer](../../scripts/collective/cut_network.py) returns
a missing shift or a threshold table, counting exchanges per
label in constant time. [The direct check](../../scripts/collective/cut_search.py)
enumerates all joint output maps by independently playing
every subset of each date. Date masks vary arbitrarily.
The ordinary periodic placements also agree with the original
compiler in all 3,549 additional tests.

| Levels | Dates | Layouts | Complete | Replayed programs |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 8 | 7 | 14 |
| 3 | 6 | 4,096 | 3,519 | 17,595 |
| 4 | 5 | 32,768 | 11,313 | 158,382 |
| 5 | 4 | 65,536 | 729 | 30,618 |

[The next question](collective-fronts.md) is how to use
fewer phases when there are restrictions on the rule family.

### Two more dates

At odd k, origin 0 and n=k+1 dates, the even checkpoints
give 5, 42 and 429 minimum placements for k=3,5,7. Test
whether the programmable slots correspond to diagonals in
a (k+2)-gon. Try unavailable slots as prescribed diagonals.
Check whether the layout can be completed exactly when none
of those diagonals cross. Extend to more missing positions,
longer blocks and predeclared forbidden sets. Compare the cost
of tolerating arbitrary predeclared erasures with those of the
fixed shortest code and another redundant schedule. Record
counterexamples off the chosen alignment. Check known results
on sorting networks and subword complexes before attributing
new mathematics. No recovery from a loss during transmission
is assumed. Use the budgets above.

### General repair budget

In an adjacent sorting pass, a cut r changes the label set
in the first r places only when it exchanges two labels.
Test the minimum number of remaining copies of each cut
**after** its last actual exchange as an upper bound for
the number of arbitrary slots that can be declared unavailable
before compilation. For an alternating list of adjacent cuts
try matching that bound by deferring the remainder of the
program by one occurrence at a failure. Nonadjacent cuts
commute. Seek an exact robust duration at b=0 of

```text
k−1 + 2R − floor(R/m),    k=2m−1,
```

where R slots can be lost. Check all origins as competitors.
Compare against an independent minimum-deletions calculation,
including failure certificates. In the fully available
alphabet try k−1+R dates. Treat the effect of extra waits
as a mathematical change of alphabet.

[The exact repair budget and placement count](collective-masks.md)
describe the two results. Their proofs use the comparator
criterion and, for the count and the polygon construction,
known results on Grothendieck polynomials and subword complexes.
