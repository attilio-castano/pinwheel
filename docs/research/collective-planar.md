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
and placements on the periodic wait alphabet, the minimum
number of variable slots is

```text
N = sum over i of (H(i)−i).
```

For maximum delay B this is hB−B(B+1)/2. The upper bound
supports independent senders, computes their minimum on
the wire and uses the original duration. The lower bound
allows one sender, completely arbitrary encoding and any
public pattern of fixed advances or holds. Even temporary use
of spare phases in the middle cannot reduce it.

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

This is a mathematical argument using results about planar
networks. The lower bound here is outside the Lean development.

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
