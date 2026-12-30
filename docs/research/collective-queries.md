# Which question costs the most on a passive bus?

Question opened at `6b9d1ea9`. Hold fixed the
[private offers](collective-options.md#offers) and the
[coordinate model](collective-dimension.md). Let the public
answer be **any function of which windows fail**. This includes
the entire report, the first or last choice, and single-bit
quota tests. Can there be an exact compiler for this whole
family? How far is a bus that canonicalizes its own results
from a bus that lets its listeners interpret them?

## Tests to try

Write N for the number of windows, k ≥ 2 for the number of
requirements per window, m ≥ 1 for the options per requirement,
R = (1+2^m)^k. A row is live if any demand survives. For a
set T of live rows consider the question restricted to failure
sets contained in T. Keep the full row at i if that question
depends on i. Discard the others. Try to prove exactly these
identifications are allowed by arbitrary further pooling.

For each i find all inclusion-minimal sets on which i matters.
Call their union as families H, and label each member Q of H
with its set D of such indices. Try one path through Q and one
optional approval on a labelled row as the only necessary
thresholds. Predict the two canonical costs

* sum of (1+m|D|) k^|Q| for binary coordinates,
* sum of m|D| k^|Q| with three or more levels.

For arbitrary decoding, try to recover the [existence bound](collective-dimension.md#exact-widths)
whenever the function depends on all N inputs.

**Extremal test.** The per-row families are antichains.
This suggests that asking for at least r failures is *hardest*
for timed coordinates at the best single rank r. The extra
binary term counts all distinct supports, which can be nested.
Try a stronger inequality by restricting to one fewer row if
the full set is absent, or to its unlabelled rows if present.
For sets of size s ≥ 2 charge (1+m|D|)/(1+ms) divided by the
layer size. Try a discount of 2/(N+1) on singleton contributions.
Check both costs against all small questions, including
nonmonotone ones. Compare with a worst-case serial exchange for
the threshold query, recording exactly who learns what.

Use the same [resource limits](collective-skew.md#construction-to-try).
One search at a time, no more than two million live cases
per partition, fresh attempts below `build/collective/`, one
Lean development thread. Leave hardware and entry untouched.
Keep algebraic widths separate from experimentally measured
clocks. Put pin experiments in the [order statistics study](collective-order-statistics.md).

## Why these and only these rows survive

Call a row live if the table still asks for any requirement
there. If the live set is T, no continuation can cause a
failure outside T. Let C(T) contain the coordinates i for which
some P ⊆ T without i satisfies f(P) ≠ f(P ∪ {i}). A function
on a finite cube is determined by its essential variables.
Here one can switch the irrelevant bits one by one without
changing the value. C is monotone, C(T) ⊆ T and C(C(T)) = C(T).
For the last equality, project the two inputs witnessing each
essential variable onto C(T).

Keep only demands and approvals on C(T). This reduction
preserves f and commutes with pooling followed by reduction.
One proof uses order. The result is the **greatest** already
reduced table contained in the input. Any such table can only
ask on C(T), by monotonicity. The meet of two reduced tables
is their raw intersection followed by reduction.

Suppose a row i of a reduced table X asks b. Use a witness
pair P and P ∪ {i} for i, asking every requirement on P with
no approvals. At i ask just b with no approvals, or waive it.
The two answers differ. Any Y indistinguishable from X after
every continuation must therefore ask b. Next hold this demand
and toggle just one approval a at i. If X grants a then the
answer flips again, so Y must grant a as well. Exchange X
and Y. Thus **every retained bit is necessary**. This even
works when the two live sets differ.

[Rows](../../Pinwheel/Collective/QueryRows.lean),
[Support](../../Pinwheel/Collective/QuerySupport.lean),
[Chart](../../Pinwheel/Collective/QueryChart.lean) and
[Probe](../../Pinwheel/Collective/QueryProbe.lean) treat
arbitrary output types. The proofs also apply to raw input
masks where a waived approval bit may have either value.

### A rule for asking two questions together

For each i, list minimal T with i ∈ C(T). To combine f and g
into the pair of answers, take the union of their lists at
each i, then discard strict supersets **at that i**.
`mergeLabels` proves this rule. It is associative, commutative
and idempotent on the lists. Further processing the two
answers can make a variable irrelevant. For example testing
whether a returned bit equals itself loses that bit entirely.

Let H consist of the distinct surviving sets Q and let D(Q)
be their labels. Every Q satisfies C(Q) = Q, by minimality
and idempotence. Therefore D(Q) is exactly Q minus the union
of the proper supports inside Q. In particular it is nonempty.
The possible reduced live sets are precisely unions of members
of H, including the empty union. One direction is by
`matters.origin` and the converse by monotonicity. Consequently
the number of states is the sum of (R−1)^|S| over these distinct
unions S. Any choice of nonempty raw rows on S realizes one.

## Exact compiler for canonical pooling

The proposed formulas hold. [Law](../../Pinwheel/Collective/QueryLaw.lean)
proves that a code of width w exists if and only if the
corresponding sum is at most w. This is for the **reduced
summary**, with a fixed electrical code that must pool by
coordinatewise minimum and answer f for all populations.
The decoder can do arbitrary work. A code for raw tables
that admits multiple physical representations of the same
reduced summary has a different specification.

1. For each support Q choose one demanded requirement in
   every row in Q. There are k^|Q| paths. A test asks for
   containment of this path, either by itself or together
   with one approval along it on a private row. Such tests
   preserve meet, by the greatest-lower-bound property.
2. They recover all bits. For a required item in a reduced
   table choose a minimal support witnessing the relevance
   of its row. Extend the item to a path within the table.
   The row is private to the chosen support, so we can query
   each approval too. With m ≥ 1 there is always at least
   one marked extension. Use one binary wire per test or
   stack the path under its marked extension on one ternary
   wire per extension. See [Path](../../Pinwheel/Collective/QueryPath.lean)
   and [Canonical](../../Pinwheel/Collective/QueryCanonical.lean).
3. Each test is itself a reduced table U. Every proper
   subtable lies below a **single** smaller table V. For a
   marked path remove the mark. Retaining it would force
   the private row and hence the entire path. For an
   unmarked path delete all private rows. Keeping any one
   of them would again force the whole path. The rest is
   the union of the proper supports within Q.
4. Some wire must rise strictly from V to U. On that wire
   the threshold at U reads *exactly* the containment test.
   If X passes, U ∧ X must be above V on the wire, so it
   cannot be a proper subtable of U. The converse is
   monotonicity. This forces distinct binary wires. Even on
   a chain of arbitrary length any tests sharing a wire are
   comparable. Two different marked tests never are. See
   [Term](../../Pinwheel/Collective/QueryTerm.lean) and
   [Rises](../../Pinwheel/Collective/QueryRises.lean).
5. [Count](../../Pinwheel/Collective/QueryCount.lean) and
   [Parameters](../../Pinwheel/Collective/QueryParameters.lean)
   enumerate these tests by disjoint support, path, then
   optional label, proving that no choices were double counted.

For first success the supports are the initial segments,
each labelled only by its last row. The timed price is
m(k + k² + … + k^N). For the whole failure vector **or the
count alone** the supports are singletons and the timed
price falls to mNk. The rows are the same. Demanding a unique
reusable code for the coarser question can be vastly costlier.
Returning the full intermediate result is one way out.

## The hardest question can be a single bit

Here is a counting argument for both predicted widths. It
also gives a test for the compiler independent of individual
truth tables. Write L(N,s) = binom(N,s). With only the marked
tests, apply the [LYM inequality, lecture 12](https://page.math.tu-berlin.de/~felsner/Lehre/DSI25/Skript-v2025.pdf#page=83)
to each label i on the N−1 other rows. A uniform random
permutation encounters at most one set on this list as an
initial segment. A size-s support on i is encountered with
probability 1/L(N−1,s−1). Sum over i and divide by N.

    Σ_Q |D(Q)| / (|Q| L(N,|Q|)) ≤ 1.

Multiply by the largest m s L(N,s) k^s. Equality in this
width bound is attained by f(P) = [|P| ≥ s] at the maximizing
rank. In fact every s-set is minimal for all its rows.

### Paying also for the unmarked paths

H itself need not be an antichain. For a singleton assign
weight 2/((N+1)N). For a set Q of size s ≥ 2 and d = |D(Q)|
assign

    (1+md) / ((1+ms) L(N,s)).

**The sum is at most one**. Induct on N, the empty and
one-element grounds being immediate.

* If the full set is absent, delete a uniformly chosen
  element and take the family of supports not touching it.
  The labels of surviving supports do not change. For s ≥ 2
  the survival probability (N−s)/N exactly cancels the
  change in the binomial denominator. For a singleton the
  expected weight can only increase. Apply induction.
* If the full set is present with d labels, every proper
  support lies in the p = N−d other rows, retaining its
  labels. For p = 0 we are done. For a singleton the ratio
  of its weight here to its weight there is
  p(p+1)/(N(N+1)) ≤ p/(N+1). For s ≥ 2 the ratio is
  L(p,s)/L(N,s) ≤ p(p−1)/(N(N−1)) ≤ p/(N+1).
  By induction the proper sets therefore cost at most
  p/(N+1) ≤ mp/(1+mN). The top costs (1+md)/(1+mN).

Take M = max_s (1+ms) L(N,s) k^s, for 1 ≤ s ≤ N. For N ≥ 2
even the discounted singleton weight times M pays its
full (1+m)k cost, using just rank two. The needed inequality
is (1+2m)(N−1)k ≥ (1+m)(N+1), true for N,k ≥ 2 and m ≥ 1.
This proves the upper bound for the binary price, attained
again by a threshold. The N = 1 case is immediate.

### Which threshold?

Both prices peak at **r = ceil(kN/(k+1))**. For the marked
price the ratio of rank s+1 to rank s is k(N−s)/s. For
binary it is k(N−s)(1+m(s+1))/((s+1)(1+ms)). If k(N−s)
exceeds s it is at least s+1, so this too exceeds one. If
k(N−s) ≤ s it is strictly below one. The marked price alone
can tie at r+1 when (k+1) divides kN. Complementing the answer
has no effect on the supports. Thus at N = 512 one can ask
for **at least 57 good windows** at k = 8, or **at least 40**
at k = 12. These are maxima over all functions of the failure
set, even ones with many outputs. The proof of this extremum
here is mathematical. Lean checks the canonical price formulas.
Arbitrary decoding has its own cost model.

## With arbitrary decoding

Assume first that every row matters globally. The two widths
are always **Nk(m+1) binary and Nkm timed**. Even an unbounded
number of ordered levels cannot lower the second price. The
old raw offer code attains both. Its lower and upper thresholds
recover all surviving demands and approvals.

Here is why the old lower bound transfers. Restrict this code
or any other correct code to inputs representing the existence
problem. Every live-everywhere input survives unchanged because
every row matters on the full set. The empty table also survives.
This is an order embedding of the old reduced summaries into
the new ones. The actual meet need not be preserved by that
embedding. Nevertheless equal observations imply equal new
summaries, since adjoining any one more participant preserves
equality of observations. In particular the two populations now
have exactly the same lower bounds from the embedded old order.
So their old summaries agree too. This transfers the
[decoded lower bounds](collective-dimension.md#forcing-the-decoded-rate)
and even the [rigidity tests](collective-rigidity.md#the-temporal-code-is-forced-too)
on two live inputs when k ≥ 3 and the number of thresholds is
minimal. All R^N distinct raw tables must still be observable
there. This conclusion needs correctness on arbitrary populations
even though two suffice to witness the variation.

[Read](../../Pinwheel/Collective/QueryRead.lean) includes the
link from populations of raw masks to populations of their
summaries. [Transfer](../../Pinwheel/Collective/QueryTransfer.lean)
and [Decoded](../../Pinwheel/Collective/QueryDecoded.lean)
prove both prices and the transfer. If some rows never matter,
one can first remove them, since restricting any other inputs
cannot make them matter. Apply the result with just the
essential rows, reindexing their inputs and output function.
