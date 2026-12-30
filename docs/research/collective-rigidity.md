# Does an optimal bus have to disclose its inputs?

Opened at `0547b0f4`. The [four widths](collective-dimension.md#exact-widths)
leave a question about the **number of distinguishable
waveforms**, even if only a one-bit answer is requested.
Can we retain fewer irrelevant distinctions at the optimal
width? Compare codes on the same reduced plans. Keep the
same arbitrary-population, common-encoder assumption.
No noise, randomization, adaptation or private side information
at the observer. Count raw observations of passive pooling,
before any local logic or feedback.

## Conjecture

Fix N ≥ 1, k ≥ 3 and m ≥ 1. With exactly Nk(m+1) binary
coordinates, predict that the order embedding derived from
any correct code is the ordinary demand and grant table,
up to permutation. Try relabelling the requirements
independently in different windows. Every test family
should then have to occupy **every** coordinate. Can
any bit be responsible for two different demands?
Test the threshold k=2 separately.

An arbitrary encoder might have extra ones. Predict that
before the first all-waived window appears in any **local**
input the pooled observation must still disclose the
entire raw intersection of the tables, including the other
windows after a joint all-waived window. Try to force
at least (1+2^m)^(Nk) distinct observations using only
pairs of live inputs of such an encoder. Compare the
sharp bound with the number of reduced summaries
((1+2^m)^k−1)^N + 1. Test whether the same goes for
thresholds if a mixture of ordered alphabets has the
same total number of binary thresholds. Charge both
ordered coordinates and thresholds.

Use the [local limits](collective-options.md#proposed-pin-experiment).
Seek general Lean proofs, with small counterexamples to any
overstrong uniqueness or fixed-population claims. This is
a combinatorial observability question. No experiments
with confidential data or new qualification runs.

## Exact binary result

For k ≥ 3, **every** correct code with at most Nk(m+1)
bits is a permutation of the raw bits with arbitrary
changes in places the normalization ignores. Precisely,
there is a fixed permutation after which *tidying each
individual word* recovers its plan. This condition is
also sufficient. See [iffRecover](../../Pinwheel/Collective/PoolingRecover.lean).

For example, on live inputs, an owner must transmit all
its demands. It can put whatever it likes in an approval
bit on a waived item. It must tell the truth about every
approval on demanded items. Consequently, for any two
live inputs the pooled word yields the **whole raw
intersection** of demands and applicable approvals.
Even when one jointly waived window has made the answer
independent of all other windows. The result concerns
aggregate properties. It does not recover the identities
of people who vetoed individual options.

[Signals](../../Pinwheel/Collective/PoolingSignals.lean)
and [Reach](../../Pinwheel/Collective/PoolingReach.lean)
prove the conjectured count. Require each input to be
live and take only two of them, **after** requiring
correctness of the code for arbitrary populations.
There are at least (2^m+1)^(Nk) different observations.
To get any prescribed sheet, have both participants
send that sheet with an extra demand in every row.
They use different extra positions and keep all the
original approvals. Their intersection recovers the
sheet. The ordinary demand and grant code attains this
upper bound across *all* nonempty populations.

For 512 windows, 8 requirements and 2 options the
number of raw histories divided by the number of
distinguishable summaries is

    5^4096 / (390624^512+1) ≈ 1.001311581.

This modest **0.131%** increase in possible words is
both sufficient and necessary at the minimum binary
width. The cost of eliminating it entirely is the
canonical width in the [first study](collective-dimension.md#exact-widths).
This is the size of a set of words. It is not a measure
of expected information or an assertion that every
approach to reducing it is expensive.

### Why the optimal code is forced

Take the order embedding d obtained by minimizing a
code over each upper cone. Repeat the demand and
approval tests from the width proof, but relabel
requirements independently in every window. The
comparisons still force Nk(m+1) distinct witnesses.
Every coordinate must serve a test, **for every
relabelling**.

Consider a coordinate high on some grant-free path.
It cannot witness an approval test, since this path
lies below every maximal table missing one approval.
Suppose the coordinate is low at both D(u) and D(v)
for distinct demands u and v. Every path on which it
is high must then contain both demands.

* In the same window this is impossible.
* In different windows, relabel the earlier demand
  as 2 and the later one as 0. Our test paths use
  only labels 0 and 1 before the test window, and
  one constant label from that window onward. **No**
  test path can carry both demands. This leaves no
  possible use for the coordinate.

Hence a path coordinate can only witness one demand.
Every live table containing u contains a path through
u. Separating this path from D(u) forces the same bit
high. All tables missing u are below D(u), hence low.
Approval bits are simpler. Only the test for a given
approval ever grants it. All other probes are below
its exclusion D. This forces d to be the raw code.

This argument is about d, not yet the private codes.
For any proposed plan x and private word e(y),
d(x) ≤ e(y) implies x ≤ y. Adding y to the upper cone
of x preserved all observations and hence the summary.
Conversely x ≤ y implies d(x) ≤ e(y) by construction.
Thus the plans whose flags are all present in the
private word are exactly the plans below y. The
greatest such plan is the result of tidying the word.
[Labels](../../Pinwheel/Collective/PoolingLabels.lean),
[Full](../../Pinwheel/Collective/PoolingFull.lean)
and [Rigid](../../Pinwheel/Collective/PoolingRigid.lean)
formalize the saturation argument.

### Two really is different

Take two windows with two requirements each. Keep
the raw approval bits. For demands send the four
answers to “do I contain this path?” Every active
table can reconstruct its demands from these paths.
After pooling, compare two pairs of grant-free paths,
using labels 0 and 1 in each window.

| Paths | Common demands | Resolved path bits |
|---|---|---|
| 00 and 01 | 0 in the first window | 0000 |
| 00 and 11 | none | 0000 |

Both are guaranteed successes. This correct
minimum-width code conceals the difference.
[Pairing](../../Pinwheel/Collective/PoolingPairing.lean)
checks the counterexample for any number of options.

### Next test

Flatten a level with values 0 through d into d
thresholds. At the optimum threshold budget try to
prove that **every** used wire is binary or ternary
and a ternary wire must pair an approval with its own
demand. At the optimum wire count as well, does this
force exactly one such wire per requirement in each
window? Compare these levels to the temporal offer
in [the experiment](collective-options.md#a-timed-three-value-offer).

## The temporal code is forced too

Count **thresholds** and **wires**. A wire with levels
from 0 to d has d nontrivial threshold tests. For example
a pulse with three ordered durations may be read by two
timed observations. This cost is specific to threshold
sampling. An independent digital representation of a
timestamp has different costs.

1. Any collection of such wires needs at least Nk(m+1)
   thresholds for k ≥ 2. Expanding each level into the
   tests it passes commutes with taking the minimum.
   [Threshold](../../Pinwheel/Collective/PoolingThreshold.lean)
   also transfers the observation lower bound at the
   optimum when k ≥ 3.
2. At the optimum threshold count and k ≥ 3 **no wire
   can have more than three levels**. Label thresholds
   by the bits from the binary theorem. If u lies above
   v on the same wire, u implies v. Test the maximal
   table denying v. It must leave v off even allowing
   irrelevant bits in a private code. The only other
   flags it loses are the approvals at that cell if v
   is a demand. Thus u is precisely one such approval
   and v its demand. This implication cannot stack
   further. See [Stack](../../Pinwheel/Collective/PoolingStack.lean).
3. At the optimum wire count Nkm too, every approval
   must have its own wire and occupy its highest
   threshold. Every demand must share a wire with
   such an approval. Consequently the choice of which
   option to pair at each site, permutations, and
   irrelevant flags are the only freedom. The low
   threshold observes the demand, the high threshold
   the chosen approval. [Match](../../Pinwheel/Collective/PoolingMatch.lean)
   proves this with variable level counts per wire.
4. [Offer](../../Pinwheel/Collective/PoolingOffer.lean)
   and [Attain](../../Pinwheel/Collective/PoolingAttain.lean)
   realize **every** choice of paired option, attaining
   both costs and the exact history count. `offer.early`
   reads the highest threshold, `offer.late` the first.
   In the proposed board the first bit of a word is
   the early result, the second the late one. Waiver
   releases neither sampling point, demand alone releases
   only the late one and approval releases both.

The code simultaneously economizes on wires and steps
for delivering the *passive* offers. The assertion does
not cover reordering across both dimensions in an
adaptive protocol or paying more thresholds to minimize
the number of histories. Keeping the entire observation
and computing on each sample as it arrives are very
different implementation choices.
