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

## Next tests on the serial price and small universes

Hold the two owners, unrestricted offers and
[deterministic conversation](collective-formulas.md)
fixed. Consider *any* symmetric Boolean question with
different answers on zero and N failures. Try taking
first differences one row at a time, replacing the
partner's row with universal waivers. At N a power of
two, iterated differences over parity should leave just
the two endpoints. This would let **either** set of
answer leaves generate all the columns for unanimous
failure. Compare the resulting bound with full indexing
for N = 512 and k = 8 or 12. For arbitrary N separately
look for the exact real rank of thresholds. Check which
steps lose tightness. In particular the parity calculation
can fail at other N.

As a finite check after the active replay, enumerate all
65,536 Boolean questions on four rows and independently
all 32,768 candidate support families there. Compare every
valid family, the composition rule and both width bounds.
On smaller tables compare the compiler directly with
indistinguishability against every other table. Include a
constructive converse if possible. Do the support families
describe exactly an established mathematical object?

## Exact two-party costs for the 512-window family

Write q(j) for any Boolean function of the number j of
failed windows. Require q(0) ≠ q(N). The values in between
can vary arbitrarily. For **each such function**, including
every nontrivial quota, the deterministic worst-case prices
are as follows. In the last column both parties learn one bit.

| N | k | m | One requester | Both |
|---:|---:|---:|---:|---:|
| 512 | 8 | 2 | 9,511 | 9,512 |
| 512 | 12 | 2 | 14,266 | 14,267 |

This is a separate serial model. Parties can alternate
speakers based on the entire transcript. Timing, silence
and the identity of the next speaker do not convey free
information. The result is for unrestricted private inputs.
Some examples on the pins could individually be much easier.

### Cancelling the middle

1. A partner can force a selected row to succeed by waiving
   every demand there. XOR a column using that choice with
   one using the original input. The result vanishes if the
   row would have succeeded. Otherwise it is the first
   difference Δq(j) = q(j) XOR q(j+1) on the other rows.
   [Columns](../../Pinwheel/Collective/QuotaColumns.lean)
   iterates this identity under arbitrary masks, so the
   column space contains the predicate of **unanimous failure**
   multiplied by Δ^N q(0).
2. Over parity, Δ²q(j) = q(j) XOR q(j+2). Repeated squaring
   leaves just the endpoints for N a power of two. The
   endpoint condition works for **either** answer colour.
   [Difference](../../Pinwheel/Collective/QuotaDifference.lean)
   proves this. For comparison, at N = 3 the threshold at
   two has four values 0,0,1,1 whose third parity difference
   vanishes.
3. Use the [formula certificates](collective-formulas.md#why-one-way-indexing-is-optimal-in-this-family)
   on unanimous failure. Each answer colour needs at least
   (R−1)^N generators. One-sided decoding has at least this
   many leaves and common decoding at least twice as many.
   [Rank](../../Pinwheel/Collective/QuotaRank.lean) allows
   arbitrary local decoders. [Offers](../../Pinwheel/Collective/QuotaOffers.lean)
   sends the entire compressed table among R^N possibilities
   plus, for a common answer, one reply bit.
4. In this example both powers round up to the same bit
   count. [Exact](../../Pinwheel/Collective/QuotaExact.lean)
   checks the numbers in the kernel and relates a quota
   to the number of feasible rows of the [same two private
   sheets](../../Pinwheel/Collective/OptionsBridge.lean).
   The endpoint condition is sufficient. It does not claim
   all questions have this price.

### Arbitrary N for thresholds, by ordinary rank

For a cutoff r on failures, 1 ≤ r ≤ N, put

    D = Σ_{s=r..N} binom(N,s) (R−1)^s.

For this query C(T) is T at size at least r and empty
otherwise, so there are D+1 private classes. Sending the
class and optionally a single reply bit gives an upper bound.

To see tightness, use the containment basis of one raw row.
Each test is the indicator of containing a specified subrow.
The square matrix of these columns is unit triangular after
ordering by inclusion. A single requirement succeeds with
matrix equal to the all-ones matrix minus the sum over the
2^m masks A of (−1)^|A| times the outer square of the test
“demand and grant at least A”. This is inclusion-exclusion
on the options. Tensor k such formulas for success and
subtract from the constant matrix. Row failure uses every
nonconstant containment column with coefficient +1 or −1
and no constant column.

The multilinear expansion of [j ≥ r] on the failure indicators
has coefficient zero on supports of size s < r. Otherwise
the coefficient is (−1)^(s−r) binom(s−1,r−1), by alternating
the binomial sum from r through s. Substitute the row formula.
The answer matrix is diagonal in the resulting containment
factorization, with exactly D nonzero entries. Its complement
has one more. This uses real rank since some of the integers
are even. Each transcript leaf contributes at most one rank
to either answer. For common answers the two budgets add.
Thus the exact prices are ceil(log₂(D+1)) for one requester
and one more for both, since 2D+1 lies strictly above the
previous power of two. This last argument is on paper.
It is an instance of the [AND rank method](https://arxiv.org/pdf/2010.08994#page=13)
on the reduced cell alphabet.

## Executable compiler and converse

[queries.py](../../scripts/collective/queries.py) accepts a truth
table indexed by a bit mask of failed rows. An entry can be any
ordinary comparable output. `analyze` visits sets in increasing
integer order, so every proper subset comes first. At Q check
the remaining rows outside the union of smaller supports.
If any such i matters it must witness a difference at the very
top edge Q versus Q without i. An earlier witness would have
already activated it. Conversely that difference forces Q
to be a support. All remaining rows become its labels.
`combine` reduces the union of the supports for jointly
requested outputs.

For small instances materialize `Layout.wires`, encode with
`read`, pool by coordinatewise minimum, then `decode` to a
reduced sheet. The data convention matches the two-option
experiment, with arbitrary m. For large thresholds use
`threshold` directly. The two canonical prices for the hardest
question at k = 8, N = 512, m = 2 have **491 decimal digits**
each. The timed price is about 1.906 × 10^490 coordinates
compared with 8,192 decoded. These counts are derived
symbolically. No attempt is made to instantiate that bus.

Conversely, take **any** family H of nonempty sets each
retaining a private label. Output the parity of the number
of members contained in the failure mask. At Q ∈ H deleting
a private label removes Q and no other contained member.
No proper subset witnesses sensitivity there. Conversely
a flip anywhere requires that at least one contained member
using that row was lost. Thus the activation sets are exactly
the predicted unions. `realize` implements this construction.
They form a union-closed family containing the empty set.
Each such family has a unique H by removing all sets generated
by smaller ones, using induction on cardinality.

[query_search.py](../../scripts/collective/query_search.py)
compares every Boolean question through N = 4 against every
candidate family. The distinct systems are 2, 7, 61, 2,480.
Complementation gives exactly the [Moore families, Table 1](https://www.sciencedirect.com/science/article/pii/S0012365X05000920).
The counts are known. The point here is the relation to the
private state and the executable question. The run tested
the weighted inequality for m = 1 and 2 and both extrema
at (k,m) = (2,1), (3,2), (8,2). Maximal questions need not
be unique. At two rows with k = 2 and m = 1 even three
distinct systems have binary price 12. The three-level
maximum of 8 has one such system.

[Unit tests](../../test/test_collective_queries.py) separately
check all pairs of 81 private tables for every Boolean
question at N = k = 2, m = 1, comparing the classes by all
continuations, each meet and each decoding. Run from the root.

```sh
python3.12 -B -m unittest test.test_collective_queries
PYTHONPATH=scripts python3.12 -B -m collective.query_search
```
