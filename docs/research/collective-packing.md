# The shortest calendar with the worst conflict

The [two-price theorem](collective-repair.md#exact-price-and-an-attaining-calendar)
leaves room to save time. Hold the periods, separate budgets,
maximum joint price and clock rate fixed. Minimize total length
among **all** slot lists at that price. Count time before the
first useful opening too. Permit trailing vetoes, extra grants,
arbitrary final phase and arbitrary use of individual allowances.
The conjectured minimizer will also minimize the number of
openings. If a receiver needs a trailing open suffix or if the
whole program has to fit in a transfer, charge that separately.

## Predictions before testing

For at least two pairwise coprime periods d_i > 1, put L equal
to their product. Take e_i in [1,L) equal to one modulo d_i
and zero modulo all other periods. The maximum joint loss
at individual allowances a_i should be Σ e_i a_i. For the
shortest schedule pack a_i copies of size e_i into the fewest
bins of capacity **L−1**. Predict exactly L slots per bin.
A bin totaling s becomes L−s vetoes and s openings.
Thus the choice of a packing becomes the choice of timing
on the wire. Compare to a separate frame per loss.

For two coprime periods k,d the larger weight exceeds L/2
and the sum is L+1. The minimum bin count would be
ceil(a/floor((L−1)/α)) + ceil(b/floor((L−1)/β)).
For (7,8) and a=b=6 expect seven frames in place of twelve.

For two incomparable periods with g=gcd(k,d)>1 and a≥b,
write a−b = gu+r as in the [price study](collective-repair.md).
The smaller price α has e=gα<L. Set H=floor((L−1)/e).
Try batching H identical g-loss blocks per L slots.
Predict the minimum length

    L(2b + ceil(u/H)) + (d+r if r>0 else 0).

For (10,12) with a=10,b=1 this predicts 193 positions
in place of 373. Check cases with a−b smaller than g.
Keep the counts of extra grants and final eligibility separate.

### Potential route to a lower bound

At each opening, let v be the number of preceding vetoes.
Track the individual losses A_i and the joint loss J. The
opening is free to the individual observers if every d_i
divides v+A_i. Regard the origin as such a point too.
At these points v+Σ e_i A_i is a multiple of L. The
weighted sum minus J is always nonnegative. If it ever
reaches L it can never fall below L again, by translating
the same bound. This would preclude an extremum.

Between two consecutive such points let c_i be the
increments in individual loss. If the weighted sum
increases, v must increase too. Apart from the opening
leaving the first point, every intervening opening costs
at least one individual loss. Try proving

    Σ (e_i−1)c_i < L.

When Σ e_i c_i < L the items fit in a bin. Otherwise
v+Σ e_i A_i increases by at least 2L. Can the items
always be split into at most two bins? Each size is
at least three. Try decreasing order and put each item
in the lighter bin. The last price increase must occur
at a free opening because of the strict weights.

For g>1 use the corrected potential at all steps. At
free points its penalty vanishes. A mixed increment
should be possible only for one loss on each side.
A pure increment should have to be a multiple of g,
and possible only on the cheaper side. Check whether
a terminal remainder can hide in a mixed step.

### Checks

Seek general arguments, Lean checks for the central
claims, and an independent shortest-path search over
raw choices of opening and veto, including repeated
or entirely closed words. Use the [usual
limits](collective-protocols.md#initial-allocation),
one host search up to 20 minutes, 1.9 million live
states per partition, 80 million logical slot checks.
Cover all incomparable pairs through 10 with small
bounds and selected triples. Check one three-period
case in which the best packing mixes prices. Log the
worst partition and preserve any counterexample before
revising. This allocation is for host work only.

## Every optimum gives a packing

[Basis.necessary](../../Pinwheel/Collective/PackingNecessity.lean)
checks an upper bound and a lower bound together for any
finite list with [certificates](../../Pinwheel/Collective/PackingItems.lean)
of the LCM and CRT weights. Repeat a period label in a
list once per unit of allowance. A label costs e_i. For
any word under the individual caps, the joint loss is
at most the total bill. At equality the individual losses
must meet the allowances exactly and there is a packing
of the bill with L times its bin count at most the word
length. The bins need not appear literally in that word.

An [invariant](../../Pinwheel/Collective/PackingLedger.lean)
avoids having to extract the free openings first. Retain
a partial packing P plus a list U of new labels. The joint
loss is at most price(P)+length(U). New labels come from
the [failed tests](../../Pinwheel/Collective/PackingResidues.lean)
on an opening. An opening with no failures has
L | v+price(P)+price(U), for preceding veto count v.
On these openings, move U into P. The same upper bound
shifted by L takes over if the joint price ever falls
a lap behind. Until then

    price(U) < L+length(U).

When U is nonempty, v+price(P) strictly exceeds L times
the number of bins. This pays for one more bin at the
next free opening. If price(U) ≥ L it pays for two.
[Two suffice](../../Pinwheel/Collective/PackingBins.lean).
If a label costs at least L/2, all the others combined
cost less than L, using the minimum label size of three.
Otherwise insert one label into the lighter of two bins.
Failure would require total price at least 3L/2 and the
strict inequality precludes that. No ordering assumption
is needed. At the target price U must be empty.

## Every packing gives an optimum

[The equivalence](../../Pinwheel/Collective/PackingDuration.lean)
holds for an arbitrary deadline, even one falling inside
a frame. [The basis](../../Pinwheel/Collective/PackingCoprime.lean)
exists for any list of at least two nonunit pairwise coprime
periods. No external arithmetic oracle supplies the CRT
coefficients. The proof uses Bézout on each period d and
the product of all the others. The resulting weight e is
a positive multiple of that product and one modulo d.
Thus e ≥ 3 and d e ≥ L.

For a bin of size s < L, the [emitted frame](../../Pinwheel/Collective/PackingEmit.lean)
has just its last s positions open. An observer loses s
modulo its period. This residue is exactly its multiplicity
in the bin, since d copies would cost at least L. The joint
observer loses s. Every observer ends aligned, so the
accounting adds across bins. In particular separated items
always realize the upper bound. Each attaining calendar
produced this way has the minimum possible number of grants.

Try periods 2,3,5 with one loss apiece. Weights 15,10,6.
All three fail to fit a bin by **two** units. Pack 15 and
10 together. Using the frames with 25 and 6 openings
takes 60 positions, down from 90. Expect 31 openings
lost jointly. Compare with 3,4,5 whose weights 40,45,36
require three frames even though two smaller weights can
share a frame in the first case. Such a comparison changes
the periods. The 60 versus 90 calculation holds them fixed.

## Checking the shortest paths directly

The [independent search](../../scripts/collective/packing_search.py)
enumerated both decisions at every reachable combination of
cooldowns and losses under the caps. It treats **every**
state as a possible stop and keeps the first path to it
in breadth-first order. All 574 cases matched the
[compiler](../../scripts/collective/packing.py) on both
maximum joint cost and minimum length. There were 32
partitions, 1,524,354 reached states in all,
194,940 at the largest and 10,739,541 logical
slot checks. The largest reduction relative to the
earlier construction was 180 slots.

These include all incomparable pairs up to ten with
caps through three. The four triples were (2,3,5)
through three, (3,4,5) and (2,3,7) through two and
(4,5,7) through one. The best shortening for (2,3,5)
was 150 slots. The test of (10,12) at (10,1) separately
checks the two lengths and prices. An added opening
breaks the first cap. That particular test checks an
attaining construction, without a shortest-path search
at those larger parameters.
