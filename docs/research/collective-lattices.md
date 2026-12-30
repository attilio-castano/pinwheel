# A single question about a finite lattice

Opened at `49302d1b` after the [arbitrary question compiler](collective-queries.md).
The distinction between plain meet and computation with
feedback needs care. What can **already** be represented
using one Boolean question and passive wires? Is there an
exact cost, and where does adding an instruction help?

## Problem

Fix the electrical operation to be bitwise AND. Imagine a
system whose answer after the current pool is a single bit.
Call two histories equivalent when *every continuation*
produces the same bit. Which finite lattices can occur as
these future equivalence classes, ordered by their meet?

Use the restricted offer model with one requirement, either
waived or demanded with no grants. Live sets then **are**
the failure sets. There is no private auxiliary bit.
Each participant can supply any subset. Charge raw positions,
reusable canonical levels, arbitrary decoders, and serial
interactions separately. Do not assume that an algebraic
construction produces fast host code.

### Conjectures to challenge

* Every finite lattice. Take a union representation and
  reduce an arbitrary raw set to the largest representable
  subset inside it. Use the [parity construction](collective-queries.md#executable-compiler-and-converse)
  or colour each join-irreducible differently from its unique
  predecessor. Are these the **only** constraints on a colour?
  What is the exact number of valid questions?
* Try one raw position per meet-irreducible, and separately
  one canonical bit per join-irreducible. Try arbitrary
  chains by grouping comparable tests. Which lattice
  constructions separate these costs most dramatically?
  Do these formulas survive if some input codes are unused?
* Can a simple rule turn this representation into a protocol
  that computes useful information as it communicates?
  Investigate the cost of computing both ways round,
  including timing, state, output time and control.
* Enumerate small instances and independent witnesses of
  minimality. Look for counterexamples where intrinsic
  lattice operations differ from ordinary set intersection
  or union. Keep the small [resource limits](collective-order-statistics.md#comparison-and-risks)
  for analysis, one search per time, below two million live
  cases per partition. Any new pin experiment will specify
  its own budget first.

## How much can one bit remember?

Take any finite lattice L. Write J and M for the sets of
join- and meet-irreducibles, respectively. Here a j in J
has a greatest strict predecessor p, written j⁻. For m in M
reverse the order. This includes atoms in J and coatoms in
M and excludes bottom from J and top from M.

**A Boolean observation f preserves all states under future
meets exactly when f(j) differs from f(j⁻) for each j in J.**

Proof. Meeting j and j⁻ with a continuation z either leaves
both fixed (j ≤ z) or takes them to the same state. This
proves necessity. Conversely, if x is not below y, take a
minimal j below x that is not below y. Every strict predecessor
of j is below y, so j ∧ y is their greatest element. The one
continuation j now compares j and j⁻. For x and y in the
opposite order exchange their names. This is also a procedure
for generating a distinguishing experiment.

Assign arbitrary colours outside J. At each j there is a
unique choice, the complement of the colour at j⁻. The
dependencies descend strictly and there is no ambiguity.
Thus there are exactly **2^(|L|−|J|)** different questions on
the named lattice, counting complements separately. On a
fixed surjection from raw bits these give exactly that many
questions inducing that particular equivalence relation.
This counts neither labelled presentations nor isomorphism
classes of lattices.

[Order](../../Pinwheel/Collective/FutureOrder.lean),
[Edge](../../Pinwheel/Collective/FutureEdge.lean) and
[Paint](../../Pinwheel/Collective/FuturePaint.lean) check the
criterion, construction, restriction and uniqueness. The
count follows by taking the size of the free colour table.
We use the usual finite-lattice notion of irreducibility,
see [Jipsen, definitions](https://math.chapman.edu/~jipsen/talks/RelMiCS2006/JipsenRAKAtutorial.pdf#page=11).

## A limit on changing your mind

Suppose more participants join and the running state descends.
The answer can flip. Count a flip when the observed bit
changes, ignoring any number of intervening silent steps.
Starting at x, let h(x) count the most elements of J on one
chain below or equal to x. This counts irreducibles, not the
length of the whole chain in L.

Every separating question needs **at least h(x) changes** in
the worst case. Visit each j on a longest such chain in
descending order, then its j⁻. The next chosen j is reachable,
since it lies below j⁻. Conversely h is nondecreasing up
the lattice and h(j) = h(j⁻)+1. Hence

    f(x) = h(x) mod 2

preserves every state and realizes the minimum simultaneously
for every x. Every descent is a legal continuation by meeting
with the destination. The result therefore transfers to a full
raw presentation, counting changes of the **function value**,
regardless of the number of wire transitions needed to observe
it. A monotone answer works exactly when J is an antichain.
Equivalently all join-irreducibles are atoms. For example,
a chain of N+1 states needs N flips. A Boolean lattice of
2^N states needs only one.

[Height](../../Pinwheel/Collective/FutureHeight.lean) and
[Parity](../../Pinwheel/Collective/FutureParity.lean) formalize
this with a maximum over paths through the distinguished
comparisons. In Boolean function theory compare
[Blais et al., Theorem 1.1](https://arxiv.org/pdf/1410.8420#page=5)
on alternations and parity of monotone functions. Here the
optimization fixes the states under all future continuations
and varies the observing question. No claim about the number
of hardware inverters follows.

## Three widths and one electrical operation

Give each wire levels 0 through k. In the ideal timing model
an edge at the earliest offered time is a minimum. It carries
k distinct nonzero thresholds. Partition a poset into chains
of at most k elements, charging one wire per chain. Write
Cₖ for the smallest such number. Unused levels are fine.

| Contract | Exact width |
|---|---|
| Every raw word legal, surject onto L by a meet map | Cₖ(M) |
| Pool gives the canonical code of the pooled state | Cₖ(J) |
| Any correct decoder for one separating bit, any nonempty population | least number of (k+1)-chains into whose product L order embeds |
| Only a meet-closed subset of words legal, surject from it by a meet map | same as decoded |

At k = 1 the first two rows are |M| and |J|. With no bound on
the number of levels they use chain covers. The last two rows
use [the usual product-order embedding](https://arxiv.org/pdf/2001.08549#page=2),
which need not preserve meets. Costs refer to wires. Counting
a timing coordinate as one wire leaves the length of the
time window, guards, fan-in and decoding work to be priced.

### Full input

In binary take a raw position for each m in M. A zero selects
that element. Decode a raw word as the meet of all selected
elements, empty meet top. AND unions the selections. To
supply x, select exactly the m above x. They meet to x by
the dual of the distinguishing experiment. Every word is
defined, including those no sender chooses as a canonical
spelling. Compose with the colouring above. Two histories of
raw words are indistinguishable exactly when the reduced
states agree. Thus **every finite lattice occurs**. Its join
need not be bitwise OR on representatives.

For necessity, decompose any preimage of m into the meet of
words differing from the maximum at one coordinate. Their
images are all ≥ m. If all are strictly higher they share
a lower bound strictly above m. Hence one image equals m.
The images of single-coordinate words on a given wire form
a chain. For sufficiency with k levels, order each chain of
M downward and select the first k−v marked tests when the
wire shows v. The desired selection for x is a prefix, so a
single choice of v suffices for each wire.

[Raw](../../Pinwheel/Collective/FutureRaw.lean),
[Axes](../../Pinwheel/Collective/FutureAxes.lean),
[Projection](../../Pinwheel/Collective/FutureProjection.lean)
and [Universe](../../Pinwheel/Collective/FutureUniverse.lean)
prove the exact packing criterion and the Boolean realization.

### Canonical output

The dual construction reads an increasing chain of J by the
last j ≤ x on that wire, with zero for none. The observation
of a meet is the minimum of the observations. Conversely
the code must be injective, since two equal codewords
cannot be distinguished by adding another participant.
A meet-preserving injection reflects order. Therefore at
least one coordinate rises from j⁻ to j. Its threshold at
the value for j tests exactly j ≤ x. If x reached it but
were not above j, then x ∧ j would reach it while lying
below j⁻. Comparable thresholds on the same wire can only
test comparable j. This also explains why a question for
which a monotone bit suffices cannot benefit from additional
levels on **canonical** wires.

[Chain](../../Pinwheel/Collective/FutureChain.lean),
[Encode](../../Pinwheel/Collective/FutureEncode.lean) and
[Program](../../Pinwheel/Collective/FutureProgram.lean)
prove necessity, sufficiency and that requiring just the
single bit forces the canonical tests.

### Decoding and restricted inputs

An arbitrary encoder must distinguish the populations of
all points above each x. Their coordinate minima give an
order embedding. Conversely, after an order embedding every
pool can be decoded by finding the greatest lattice point
whose code lies under the received word. It is the meet.
See [the general decoder argument](../../Pinwheel/Collective/PoolingEmbed.lean).

Even if inputs themselves must pool to another legal word,
we can admit precisely the words for which that greatest
point exists. Intersecting two principal ideals gives the
ideal generated by the meet. Conversely each state x has a
minimum representative, formed by taking the meet of words
in its fibre. This embeds L by order. If x ≤ y the meet
of their representatives still represents x and so must
equal the minimum representative of x. For the converse
apply the projection to that equality.

[Partial](../../Pinwheel/Collective/FuturePartial.lean) and
[Decoder](../../Pinwheel/Collective/FutureDecoder.lean) prove
the equality of the two budgets. In particular, "some input
words unused" changes the first answer only when there is
**no obligation** to extend the projection to all words.

All these algebraic programs use one fixed observation rule.
They illustrate the semantic power and costs already present
in passive pooling. They do not implement non-idempotent
accumulation. In particular two copies of the same word have
exactly the effect of one.
