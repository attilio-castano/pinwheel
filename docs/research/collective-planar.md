# How many decisions must depend on the sender?

A guard takes h possible inputs P(i) to outputs Q(F(i)).
Both [placements](collective-fronts.md#change-coordinates-between-layers)
are strictly ordered on one turn of length k. Each date moves
a trajectory either zero or one position forward. The motion
at a given date and residue is common to all input trajectories.

Use an arbitrary public nondecreasing limit H on 0,…,h−1
with i ≤ H(i) < h. Accept **all** nondecreasing F between
identity and H. A variable slot is a date and a residue at
which some two accepted programs make different decisions.
Count it once even if it duplicates another bit.

**Result.** Whenever the family is feasible at a given duration
and placements, even with a different public restriction
at each slot, the minimum number of variable slots is

```text
N = sum over i of (H(i)−i).
```

For maximum delay B this is hB−B(B+1)/2. The upper bound
supports independent senders, computes their minimum on
the wire and uses the original duration. The lower bound
allows one sender, completely arbitrary encoding and any
public pattern of fixed advances or holds. Even temporary use
of spare phases in the middle cannot reduce it.

[The direct construction](#a-direct-construction-without-weights)
gives a feasibility test and a compiler for arbitrary masks.
It also proves optimality. Freeze every slot on which a given
single-sender implementation is constant. It remains feasible.
Constructing N distinct gates in that restricted mask forces
at least N originally variable slots. Equivalently there is
an injection of the N comparisons into the variable slots of
**any** successful implementation.

This is about **programmability of the physical calendar**.
The result requires the same word to work at every start and
to land at the actual specified position. General decoders
and instructions with a different transition rule are outside
the bound. A compressed description of a word may be shorter.
Every fixed position still consumes time on the current guard.

## Attaining the bound

Take the [separated identity trajectories](collective-fronts.md#why-one-reference-suffices)
p(t,i). The other extreme H gives the necessary speed limit
Q(H(i)) ≤ P(i)+n. It also suffices, since every requested
target now fits the same interval.

For a waiting trajectory i at date t compute
D(t,i) = p(t,i)+n−t. This is the destination obtained by
releasing now and moving at full speed. Change the program
only if D(t,i) equals some Q(j), i < j ≤ H(i). Then grant
the release exactly when F(i) ≥ j. Keep other reference waits
fixed and leave the remaining slots open.

Why can we close the other waits? The known trajectory for a
requested target follows the reference or runs at full speed.
In the first case it already follows this prescription. In the
second case its own destination is the residue of D(t,i)
modulo k, so the original decision may be used whenever
D(t,i) is congruent to any output. In fact, any difference
from the identity program needs

```text
Q(i) < D(t,i) ≤ Q(F(i)).
```

There is at most one representative of each residue in that
interval and its union with the placement. Thus a change
requires exact equality to some Q(j) in the indicated range.

D starts at P(i)+n and ends at Q(i). It decreases by one at
each wait, staying constant otherwise. Each threshold is
therefore encountered at exactly one wait. Distinct starts
cannot share a slot. Identity and H disagree on every such
comparison. A group of providers all grant exactly when the
minimum of their outputs reaches the threshold.

[Thin](../../Pinwheel/Collective/FrontThin.lean) proves
the new rule on arbitrary separated trajectories, including
a group and the booking interpreter.
[Slots](../../Pinwheel/Collective/FrontSlots.lean) proves
existence, uniqueness, the threshold readout and the
converse for every changed bit.
[Caps](../../Pinwheel/Collective/FrontCaps.lean) proves
the criterion and [composition interface](../../Pinwheel/Collective/FrontChain.lean)
for general H. The count follows by this bijection. With an
additional public floor L satisfying i ≤ L(i) ≤ F(i), releases
with j ≤ L(i) become constants. This removes those comparisons
on this layout. The lower bound below assumes the entire
family from identity.

## Why even one sender needs N

Here is the original argument via planar network weights.
It is independent of the later direct proof. The construction
of the strip in step 1 is used in both. Steps 2 and 3 are
outside the Lean development.

### 1. Cut the cylinder open

Take one word serving identity. Its h trajectories Rᵢ stay
strictly ordered, and Rₕ₋₁ < R₀+k throughout. Otherwise a
monotone periodic suffix could not end at the distinct
positions Q(i) in order.

Draw a directed graph by date from left to right in the
closed strip between R₀ and Rₕ₋₁. At each vertex retain
every edge used by the encoder at that date and residue,
dropping edges outside the strip. The edges are horizontal
or go up by one. They meet only at vertices. Add degree-one
sources and sinks at the boundaries, and keep only vertices
on some source-to-sink path. Each outdegree-two vertex charges
one **distinct** variable slot because the strip spans less
than one turn. Write V for their number.

For a profile F and a subset of starts on which its outputs
are strictly increasing, the corresponding paths in the
original word must be vertex-disjoint. Keep just those paths.
Clip each path Xᵢ between Rᵢ and R_F(i) at every date.
Pointwise minima and maxima of two paths take existing edges
because the paths cannot cross without meeting. Strict order
is preserved, since all three lists of paths are strictly
ordered on this subset. This supplies disjoint paths inside
the strip, even if the original word used other turns. We
allow arbitrary recombination in this graph, potentially
granting the encoder extra choices.

### 2. Price the graph by its positive weights

Assign independent positive real weights to the retained edges.
Let M be the h-by-h matrix of sums of path weights, where
path weights multiply. A minor sums the weights of disjoint
ordered path families. To see this, expand the determinant
and cancel intersecting families in pairs by switching the
two tails at the first intersection. Only the order-preserving
permutation survives by planarity. Thus M is totally nonnegative
and every routing above gives a strictly positive minor.
In particular its determinant is positive by identity.

Place the boundary columns in the order A₀,…,Aₕ₋₁,Bₕ₋₁,…,B₀.
Take the A columns to be the standard basis and Bⱼ to be
column j of M with row i multiplied by (−1)^(h−1−i).
Reversing B and these signs make each maximal minor equal
to the corresponding minor of M. These are the usual
Grassmannian boundary measurements in the source chart.

Every M obtained here uses at most **h+V real parameters**.
At each internal vertex, processing from sinks backwards,
divide all outgoing weights by a common factor making one
of them one, and multiply all incoming weights by that factor.
This preserves all path products. There is one free weight
at each source and each split. The entries are polynomials
in these weights.

Two facts from Postnikov's
[Theorem 4.10](https://arxiv.org/pdf/math/0609764#page=14)
and [Proposition 17.4 and Corollary 17.7](https://arxiv.org/pdf/math/0609764#page=63)
are important here.

* Varying positive weights fills the whole totally nonnegative
  Grassmann cell of this planar network.
* A cell with weakly smaller ranks on every cyclic interval of
  boundary columns lies in its closure. Indeed the lexicographically
  first basis starting from any boundary column takes as many
  elements as possible from every successive prefix. These
  counts are the cyclic interval ranks in the order test.

### 3. Force a large cell into the closure

Consider the staircase of positions (i,j) with i ≤ j ≤ H(i).
It contains h+N entries. Take a matrix U supported there with
values ε^((i−j)²) for a sufficiently small positive ε.

Every minor with an allowed matching has an order-preserving
one. Uncrossing two matched pairs stays in the staircase by
monotonicity of H. It strictly decreases the sum of squared
distances. Thus the order-preserving term uniquely dominates
as ε tends to zero. The finitely many such minors are all
positive simultaneously. Every other minor vanishes throughout
the support pattern. The same holds on an open set of the
h+N entries near U.

**Every positive minor of U has a routing in the graph.**
For ordered pairs i₁ < … < iᵣ and j₁ < … < jᵣ in the
staircase, extend the partial assignment by

```text
F(i) = max({i} ∪ {jₐ such that iₐ ≤ i}).
```

This is a legal profile by monotonicity of H. Apply step 1.
Consequently every nonzero maximal minor of the boundary
matrix for U is nonzero for M. This gives the required
rank comparison on *all* subsets of columns, since any
independent subset extends to a basis. In particular it
holds on cyclic intervals. The open set from the previous
paragraph is in the closure of the boundary measurements.
Normalization to the source chart is continuous there.

Project to the h+N staircase entries. If V < N, polynomial
functions of just h+V weights must satisfy some nonzero
polynomial relation. For example, the number of monomials
up to degree D in the projected entries grows as D^(h+N),
while their substitutions span a space of size at most a
constant times D^(h+V). Such a relation persists on the
closure, and cannot vanish on an open set. Therefore V ≥ N.

This use of real weights is only a counting argument. The
hardware makes binary decisions. No analogue weights, random
path choices or extra hardware are assumed.

## When the public schedule has holes

Keep P, Q and H, but allow a separate decision alphabet
at every date and residue. A slot can be forced to advance,
forced to wait, or programmable. Try checking just identity
and the maximal contiguous runs of valid equal displacements
along the staircase. For each run, demand vertex-disjoint
paths from its starts to its targets. Investigate whether
this decides the existence of a common private encoder, with
no restriction to a previously chosen sorting layout.

Try lifting the rank argument to path costs with unique
shortest paths. The aim is to obtain one path per source and
target pair, ordered routes disjoint, with each target choosing
a consistent direction at a shared vertex. Use the resulting
paths as a finite certificate. Test against direct actions,
all partial linkages and independent small encoders. Also ask
whether the N-slot lower bound remains attainable inside
each feasible mask. The [study limits](collective-fronts.md#work-and-evidence-limits)
continue to apply.

### A path criterion

The following conditions are equivalent for any such schedule.

1. One sender can realize each F, including every starting label.
2. There is a program for identity. For every positive d and
   every maximal consecutive run of indices i satisfying
   i+d ≤ H(i), there are disjoint paths from those P(i) to
   the corresponding Q(i+d) in the strip.
3. There is a common distributed compiler using only constants
   and gates of the form F(a) ≥ b. Each provider sends its own
   calendar. The joint word realizes their pointwise minimum.

Any disjoint identity program can supply the strip. In (2)
choose a single run at a time. For a uniform B this checks h
paths for identity, h−1 for shift one, down to h−B paths
for shift B. It asks for no simultaneous disjointness between
different shifts.

Clearly 3 implies 1. For 1 implies 2 use the extension and
clipping from the lower bound. A run is just an increasing
partial assignment. For 2 implies 3 we first obtain the same
open set of boundary matrices in the closure, and then use
a different consequence of that inclusion.

#### Why the runs suffice

For cyclic interval ranks it suffices to consider the following
cases in the boundary chart above. Intervals in one side have
full column rank. Intervals containing a whole side have rank
h. An interval meeting one seam uses either prefixes of
both sets of labels or suffixes of both, because B is reversed.

For a prefix of A and a prefix of B, eliminate the A columns.
The remaining rectangle in U uses a suffix of the rows and
a prefix of the columns. Its rank is the size of the overlap
by upper triangularity and positive diagonal. Identity gives
at least this rank in M.

For a suffix of each, eliminate A and write the remaining
rectangle as rows [0,r) and columns [s,h). Suppose its rank
in U is t > 0. A matching of size t exists. In order, its
row indices are at most r−t+l and its column indices are at
least s+l for l=0,…,t−1. Then H(r−t+l) ≥ s+l. Also
t ≥ r−s by the diagonal. Thus the pairs

```text
r−t+l  →  s+l
```

lie on a single legal diagonal, with displacement s−r+t.
Their paths are supplied by identity or by a subrun of
one of the tests. This gives rank at least t in M. All
cyclic ranks suffice by the same closure theorem.

#### Converting path sums into decisions

Choose ε sufficiently small in the staircase matrix U. By
closure, positive edge weights exist with the matrix of path
sums as close to U as desired. For each allowed pair (i,j)
choose a maximum-product path G(i,j). A generic arbitrarily
small perturbation can make these choices unique. Two distinct
paths have distinct edge monomials, so finitely many equality
conditions can be avoided. Every subpath is optimal between
its endpoints, and two chosen paths that split cannot meet
again. Otherwise an optimal subpath could be substituted,
contradicting uniqueness.

For i < r and j < s the paths G(i,j) and G(r,s) cannot meet.
If they did, swapping tails at a common vertex would give
paths to the exchanged destinations of the same product.
With C an upper bound on the finite number of paths per
pair, this would require

```text
M(i,s) M(r,j) ≥ M(i,j) M(r,s) / C².
```

At U the ratio of crossed to ordered products is either zero
or ε^(2(r−i)(s−j)). Take it strictly below 1/C² for every
pair before approximating and perturbing. This contradiction
establishes disjointness.

Now collect the chosen paths using each vertex. If all agree
on an exit, fix that decision. Otherwise all movers finish at
strictly higher destinations than all waiters. They separate
right here and cannot meet again. Every mover also has a
weakly smaller source index than every waiter, by the
disjointness just proved. Set

```text
a = largest source index among movers
b = smallest destination index among movers.
```

The slot releases when F(a) ≥ b. For a moving cell (i,j)
with F(i)=j, we have F(a) ≥ F(i) ≥ b. For a waiting cell
with F(i)=j, we have F(a) ≤ F(i) < b. So every start i
follows G(i,F(i)). Each gate distributes over the minimum.
A decision unused by any path can be set to any allowed
value. The single-turn strip prevents conflicting copies of
the same physical slot.

This also gives a second proof of the variable-slot bound.
The paths with source i form a tree with H(i)−i+1 leaves,
hence H(i)−i binary branches. Trees for different sources
cannot branch at the same vertex. Otherwise the waiter of
the lower source and mover of the higher source would be
strictly ordered paths meeting. There might also be splits
involving only paths from different sources. This argument
alone does not exclude extra variable slots.

## A direct construction without weights

There is a shorter constructive proof. It also shows that
inside **every** feasible mask we can program exactly N slots.
The argument below supersedes the need for Grassmannian
results or search in the compiler.

### Least paths

Allow arbitrary subsets of the two step choices at each vertex
inside the identity strip. Pointwise minima and maxima of paths
are paths. Wherever two paths agree, either continuation can
follow either prefix. Both assertions use the unit step size.

Write c=(i,j) for a cell, meaning i ≤ j ≤ H(i). Say c ≺ b if
both coordinates are strictly smaller. Seek paths G(c) from
P(i) to Q(j), requiring G(c) < G(b) at every date for c ≺ b.

Process the cells in row order. Choose the pointwise least
path strictly above the paths for all strict predecessors.
There are finitely many paths and the minimum operation preserves
all the constraints. Later choices cannot require an earlier
path to be higher. In particular the result is **locally least**.
Any path for a cell strictly above all its strict predecessors
lies above the chosen path.

If c is weakly below b in both indices, then G(c) ≤ G(b)
pointwise. Otherwise taking their minimum lowers c while
preserving its endpoints and strict predecessors.
This reasoning already applies when the two cells have been
processed and b is not yet followed by other cells.

### Why the run tests suffice, directly

We need to know that no greedy choice fails. Assume the
tests passed and work up to the first candidate failure (i,j).
Trace its displacement d=j−i backwards along the diagonal to
the first consecutive permitted cell (r,r+d). Use the
disjoint test paths D for that segment of the run.

For d=0, identity itself supplies an upper bound for each
greedy choice by induction. Otherwise all cells (a,a+d−1)
for r ≤ a ≤ i have already been processed. Take the pointwise
maximum of each Dₐ with G(a,a+d−1). These paths still have
the required endpoints and are strictly ordered. Every strict
predecessor of (r,r+d) has second coordinate ≤ r+d−2.
Indeed, for r>0 maximality of the run gives H(r−1)<r+d−1.
So the first maximum clears all previous constraints.

For each subsequent cell, the preceding cell of the run
weakly dominates all of its strict predecessors. The previous
maximum dominates that preceding cell's greedy path. Thus the
current maximum is a candidate above every required path.
This proves existence through (i,j), contradicting failure.

Equivalently, if every chain for ≺ has disjoint paths, take
the minimum disjoint family for each chain and then the maximum
over chains ending at each cell. Extending a chain can only
raise its minimum paths. This gives another existence proof.

### The order of two paths can change only once

Take A=G(i,j) and B=G(r,s) with i ≤ r and j ≥ s.
For dates t ≤ u we claim both implications

```text
A(t) ≥ B(t)  implies  A(u) ≥ B(u)
A(t) > B(t)  implies  A(u) > B(u).
```

Induct on i+r. The only smaller pairs needed have a strict
predecessor in place of one of the two cells.

First suppose A(t) ≥ B(t). On the suffix from t onwards
replace B by min(A,B). This preserves its endpoints and
matches its prefix at t. A strict predecessor C=G(v,w) of B
satisfies C(t) < A(t). If v<i then C<A everywhere by
strict order. If v≥i then A is from a weakly earlier input
to a higher target, and the strict implication for i+v<i+r
gives A>C on the suffix. Local minimality of B proves the
first implication.

For the strict implication, suppose A(u) ≤ B(u). On the
prefix through u replace A by min(A,B). The endpoints again
match. Any strict predecessor C=G(v,w) of A has C(u) < B(u).
If w<s, strict order gives C<B everywhere. Otherwise use
the contrapositive of the weak implication for v+r<i+r to
obtain C<B on the prefix. Minimality of A gives A(t) ≤ B(t)
as claimed.

Thus paths meeting at a vertex and taking different exits
must have higher targets for the movers than for the waiters.
For ordered sources, strict coordinate order precludes a
higher target at a higher source. In the remaining case, if
the earlier source were to wait while its target was at least
the later mover's target, the first implication would fail.
This proves exactly the gate inequalities used above.

### Why no extra comparator is needed

Fix a split vertex at position x on date t. Take a mover
A=G(i,j) and a waiter B=G(r,s) minimizing (r−i)+(j−s).
We know i ≤ r and s < j. Suppose i < r.

The cell (r,j) exists because H is nondecreasing. Its path
is at least x at t by weak order. Among (r,j) and its
**strict** predecessors at position ≥ x at t, choose a cell C
minimizing the sum of its indices. Every strict predecessor E of C is
below x at t. Then E is below B on the whole prefix through t
and below A on the whole suffix from t. These are exactly
the predecessor comparisons of the preceding proof, since E's
indices are strictly below r and j.

Consequently min(C,max(A,B)) is an admissible replacement
for C. It has C's endpoints since max(A,B) starts at P(r)
and ends at Q(j). Minimality forces C(t)=x. If C is a strict
predecessor of (r,j), it has first
index ≥ i and second index ≥ s by strict order with A and B.
If it moves, pairing it with B shrinks the chosen sum since
its target is < j. If it waits, pairing it with A shrinks
the sum since its source is < r. Otherwise C=(r,j) itself. It must move because it cannot
wait with target j while A moves. Pairing it with B shrinks
the sum by r−i. In all cases there is a contradiction.

Therefore each split is a branch of the paths for a **single
source**. For that source paths remain together up to their
first divergence and never meet again, by the strict implication.
Their outputs are consecutive and ordered. Each branch separates
exactly one pair of adjacent targets and each adjacent pair
splits once. Two different source trees cannot both branch at
the same site. Hence there are exactly N variable slots and
each threshold appears once, even with forced choices of
both kinds.

## Seven switches lose to three

Number the five physical positions 0 through 4. Odd positions
always advance. Let P=(2,3,4), Q=(2,4,5) and H=(2,2,2).
A question mark gives a programmable decision, 0 forces a
wait and 1 forces progress. Each row below is one date.

| Date | Seven free | Three free | Meaning of the free bit in column three |
|---:|:---:|:---:|---|
| 0 | `?1?1?` | `01?11` | F(0) ≥ 2 |
| 1 | `?1010` | `01?10` | F(0) ≥ 1 |
| 2 | `?1?1?` | `0101?` | F(1) ≥ 2 |

The seven-switch mask realizes identity and H. It can also
take P(0) to Q(1), and P(1) to Q(2), individually. It cannot
do both at once. For P(0) to reach 4 it must advance on day
zero. Otherwise the compulsory wait on day one strands it at
2 or 3. Advancing means reaching 4 on day one, where the path
from P(1) has to wait. They coalesce and can no longer reach
distinct outputs. The displacement-one test fails.

Making just the middle decision at position 2 programmable
repairs this failure. The table also fixes five redundant
decisions. For instance, a sender offering (1,1,2) and a
sender offering (0,2,2) send 010 and 001 respectively on
the three free sites. Their resolved word is 000. Neither
sender offered the resulting identity profile. Every start
is served by the same word.

## Implementation and evidence

[Compiler and certificate verifier](../../scripts/collective/planar.py)
use lifted coordinates, including turns. For a path above a
known floor, propagate a viable interval backwards from the
singleton destination. Interior sites can always stay in the
next interval or step into it. Only the two boundary tests
and the floor matter. Return by the lowest viable edge at
each date. Monotonicity of unit steps makes this the pointwise
least path.

For identity, start the first lower bound at P(0) and solve
all h paths in sequence with unit gaps. Raise the first bound
if the last path impinges on it from the previous turn. Every
solution bounds this iteration above. A strict update raises
at least one integer and no solution can ever exceed P(0)+t
on the first path. Thus the iteration terminates, including
infeasible instances. After identity, each cell costs O(n+1)
time. Only the preceding row's largest strict predecessor is
needed. An existing solution can be clipped to the strip, so
testing the unbounded least path against the top suffices.
A certificate stores (h+N)(n+1) lifted positions. The verifier
checks endpoints, edges, local direction implications and
exact coverage of the threshold set. It can accept other
sound certificates without trusting greedy search.

[Independent search](../../scripts/collective/planar_search.py)
compares actual switch play, partial disjoint assignments,
the run test and the compiler. The seven exhaustive partitions
enumerate both forced polarities and the free choice everywhere
listed, including every ordered identity image and every cap.
Only even positions vary in the last partition.

| k | P | Dates | Masks |
|---:|---|---:|---:|
| 2 | 0,1 | 2 | 81 |
| 3 | 0,1,2 | 2 | 729 |
| 3 | 0,1 or 0,2 or 0,1,2 | 3 | 59,049 |
| 4 | 0,1,3 | 2 | 6,561 |
| 5 | 0,2,4 | 3 | 19,683 |

Across 86,103 masks and 1,118,464 settings, 34,592 masks had
no possible identity image. Of 352,419 families at the remaining
endpoints, 154,607 passed and 197,812 failed. The search checked
1,265,491 partial assignments, stopping at first failure, then
replayed 209,491 profiles and 348,557 pairs. It tried 264,816
explicit threshold or constant assignments in the first two
partitions. All decisions and costs agreed. Seed 1313 also
tested 1,579 random cases through six labels, including 189
feasible instances. It skipped 1,421 with over 18 free slots.
This is functional evidence on a discrete model.

```sh
PYTHONPATH=scripts python3.12 -B -m collective.planar_search
python3.12 -B -m unittest test.test_collective_planar
```

### Checked strip lemmas

[Existence](../../Pinwheel/Collective/PlanarExistence.lean)
proves that the independent diagonal tests give a locally
least family. It fills cells in order of i+j, which has all
the necessary earlier cells available just as row order does.
[Diagonal](../../Pinwheel/Collective/PlanarDiagonal.lean)
supplies each candidate above the strict predecessors.
[Minimum](../../Pinwheel/Collective/PlanarMinimum.lean)
derives the pointwise least path from closure under minimum.
[Order](../../Pinwheel/Collective/PlanarOrder.lean),
[Meet](../../Pinwheel/Collective/PlanarMeet.lean) and
[Gate](../../Pinwheel/Collective/PlanarGate.lean) prove
the two implications for inverted pairs, existence of a
same-source split, and the two uniqueness directions plus
existence for every adjacent comparison. These statements
allow arbitrary local subsets of the zero and one steps on
the line. They use no external classification theorem.

## How few timetables diagnose a layout?

Fix the public h and H. Ask for a list of legal profiles that
certifies an arbitrary mask by **independent** reachability
tests. A successful certificate must imply reachability of the
whole family. Compare lists by their number of profiles. This
is a question about what can be learned by running private
timetables as black-box tests. A compiler with the mask itself
can still check paths directly.

For d from zero to the maximum H(i)−i use

```text
F_d(i) = min(i+d, H(i)).
```

These profiles are legal by monotonicity. Each tests all the
runs at its displacement. Thus for a limit of B, B+1 tests
suffice, even when the set of private profiles is exponential.
For H(i)=min(i+B,h−1) investigate whether each such test is
mandatory. Try masks that realize every other allowed profile,
using adjacent generators and a single missing rank. Also
test symmetry and irregular H. Keep the same search bounds,
compile only against the unchanged digital alphabet for any
pin-level follow-up, and account separately for the public
preparation cost and the resulting communication.

### Test a single obstruction

For any maximal run a through b at displacement d, try a
mask excluding precisely those profiles agreeing with the
entire run. Take a common logical wheel of width h, input
0,…,h−1, output 1,…,h, and h dates. For d>0 use one initial
advance, then close the boundary just below b+d after d−1
further dates, and reserve the last date for moves at or
above a+d. Try to restore every other profile by compressing
a missing output at the penultimate boundary. For d=0 use an
initial loss of rank one, allowing the merging pair to vary.

Check all masks from this construction against direct actions,
first on the logical wheel and then expanded on the actual
even positions of width 2h−1 with two dates per logical date.
Test all admissible run endpoints through seven labels and
all caps within the existing per-partition budget. Test the
general relation between covering runs and sufficient lists
against smaller complete mask enumerations. These checks
concern test design and the functional checkpoint rule.

### Checked periodic compiler

* [Wheel](../../Pinwheel/Collective/PlanarWheel.lean)
  defines the physical masks, lifted trajectories and profile family.
  [Frame](../../Pinwheel/Collective/PlanarFrame.lean) cuts at any
  identity word and proves clipping preserves each disjoint routing,
  including across the seam.
* [Tests](../../Pinwheel/Collective/PlanarTests.lean) reduces
  the hypothesis to the capped shifts. [Release](../../Pinwheel/Collective/PlanarRelease.lean)
  respects the public mask at every residue, including unused sites.
  [Compiler](../../Pinwheel/Collective/PlanarCompiler.lean)
  proves each selected trajectory follows the emitted decisions.
  `feasible_iff` and `ready_iff` give both equivalences.
* [Price](../../Pinwheel/Collective/PlanarPrice.lean) gives the
  two uniqueness directions, the readout and the converse for
  every variable physical site. [Examples](../../Pinwheel/Collective/PlanarExamples.lean)
  restricts new programs to decisions observed in demonstrations.
  `Library.lower` injects the threshold set into the actual varying
  physical slots of *any* successful one-sender library. Counting
  the set row by row gives the sum N above.
* [Group](../../Pinwheel/Collective/PlanarGroup.lean) proves the
  bitwise joint word equals the compiler applied to the pointwise
  minimum. [Transfer](../../Pinwheel/Collective/PlanarTransfer.lean)
  connects to the existing booking interpreter and chain rules at
  width 2m−1 when waits are limited to even positions. Composition
  permits new dates, placements and masks at successive blocks
  with matching boundaries. No side information about which input
  arrived is needed to choose the next block.

The Lean proof uses mathematical choice to select least paths.
The certificate verifier, Python search, timings of host commands
and pin traces remain separate checks.

### Complete characterization of effective tests

A list of legal profiles certifies **every** public mask and
layout if and only if it covers each maximal run. Covering
a run means some profile agrees with it on all its inputs
at once. Include the full identity run. Sufficiency follows
from the strip criterion. The demonstration below proves
necessity on one fixed pair of placements and one duration
for each h, even with only the even checkpoints.

Consequently the minimum size is exactly

```text
1 + max_i (H(i)−i).
```

Take i maximizing the difference. For each displacement from
zero to this difference there is a required run through i.
Its demanded output at i differs from all the others.
The capped shifts attain the lower bound.

For H(i)=min(i+B,h−1) each run has a *unique* extending
profile. Its last output is h−1 and all later inputs must
also go there. Every one of the B+1 shifts is indispensable.
For other H there can be choices. With H=(1,1,4,4,4) one may
replace the shift (1,1,3,4,4) by (0,1,3,4,4) in the three
tests, since H itself already covers the run from 0 to 1.

This lower bound concerns successful reachability queries,
one complete input-output map per query, with unknown mask.
It also applies to the all-yes branch of adaptive deterministic
testing. It does not price inspection of the mask itself,
or observations richer than yes or no.

### A mask with one specified defect

Use h≥2. Start at 0 through h−1 and end at 1+F(i). Take h
dates on a wheel of h phases. Following the first date all
paths lie between 1 and h, and the remaining instructions are
described on positions 0 through h−1 **after subtracting one**.
The last position always holds.

For the identity run, force the bottom input to move on the
first date and the top input to wait. Leave the rest free. This
squeezes h starts into h−1 positions. For any other profile,
choose an adjacent pair a,a+1 with equal outputs. Such a pair
exists since identity is the only strictly increasing map in
the family. Advance all inputs through a and hold the others.
The intended pair merges. All remaining objectives are ordered,
consistent at the merge and reachable by advancing up to their
targets during the last h−1 dates.

For a positive displacement d let a,…,b be the run, X=a+d and
Y=b+d. Maximality and monotonicity give H(b)=Y and, if a>0,
H(a−1)≤X−2. This is the crucial reason that a different run
can be left unaffected.

1. Advance every input once. In the new coordinates this
   leaves them at 0 through h−1.
2. Use h−2 dates. On the first d−1 allow any movement.
   On the rest forbid crossing Y−1 to Y.
3. On the last date forbid advances below X.

All paths from inputs ≤b are below Y before the last date.
All paths reaching ≥X have to be at least X already then.
Agreeing with the run requires b−a+1 distinct positions
between X and Y−1, where only b−a are available.

Conversely take any profile F disagreeing somewhere on the
run. Some target in [X,Y] is missing from F(0),…,F(b),
since inputs before a are below X and otherwise the run
would be forced by order. Let m be the largest missing
target. For inputs through b, reduce every target above m
by one. Keep all other targets. Call this intermediate list J.

* If j=F(i)>m for i≤b, targets j+1 through Y all occur later
  in the prefix. Hence b−i ≥ Y−j and j−1 ≥ i. The new target
  is reachable from below. All changed targets are at least
  X after reduction. No unchanged prefix target collides with
  a changed one because m was missing.
* J is nondecreasing, J(i)≥i and J(i)−i≤h−2. The last bound
  only needs checking at i=0, where J(0)≤Y−1. Any input
  whose J(i)≥Y has i>b, so it can cross the barrier in the
  initial d−1 free dates. Advancing up to J in step 2 is
  therefore possible. In this prescription a trajectory at
  date t is min(i+t,J(i)). Ties have the same continuation.
* If any entry was reduced, Y occurs in the prefix, so all
  inputs after b have targets ≥Y. Step 3 can advance exactly
  the reduced entries, restoring F without conflicting demands.

To implement these tests on the Pinwheel alphabet take width
2h−1. Multiply the initial positions by two. Allow each decision
at its corresponding even residue, then hold **all** even
residues one date later. Odd residues always advance. Every
logical move takes the path to the next even residue, including
the short seam where the second date simply holds it in place.
The end placement is (2,4,…,2h−2,2h−1). This works for every
mask in the construction in exactly 2h physical dates.

### What demonstrations buy

Given successful example words, keep only the two-valued
decisions that actually varied. Force the others to their
common value. Every demonstration still succeeds. A covering
list therefore lets us recover the whole joint library from
examples, even if each example was programmed independently.
There must be at least N disagreements, and the new compiler
needs just N. This uses no inference about untested properties
of physical devices. It assumes the stated deterministic rule
and independently selectable physical sites.

[Code](../../scripts/collective/planar_probes.py) checks the
examples, finds gaps and constructs counterexamples. It may
reject an incomplete demonstration set even if direct analysis
of the original mask could find a program. [The comparison](../../scripts/collective/planar_probe_search.py)
uses independent switch play. Through seven labels it checked
624 caps, 2,352 runs and 209,210 profile/run combinations,
of which 8,493 were excluded exactly as predicted. It compared
the entire reachable images on the logical and expanded wheels
for all 132 different obstruction layouts. For h=2,3 it also
tested all 19,764 ternary masks at the chosen logical boundaries
and all 64 subsets across all caps. Precisely 13 subsets suffice.
It learned from 4,839 feasible cases and replayed 10,455 profiles,
freezing 2,042 extra decisions across the examples.

```sh
PYTHONPATH=scripts python3.12 -B -m collective.planar_probe_search
python3.12 -B -m unittest test.test_collective_planar
```

The proof of the diagnostic lower bound here is mathematical.
The checked example theorem uses the canonical capped shifts.
General run coverage and the isolated obstructions above are
checked separately by the search.

## A different use of a programmable schedule

The [alignment investigation](collective-alignment.md) asks
whether time can also carry the boundary state passed between
**different** workers evaluating a two-dimensional problem.
