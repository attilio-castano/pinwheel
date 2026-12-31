# Use the launch date a second time

The [two-window calendar](collective-overlap.md) tolerates a
one-clock variation at launch. But the first reported date
still contains the actual delay. Can we program it, recover
the resulting extra digit from the same two dates, and
cross the 1,985-slot ceiling?

## Prediction before testing

Keep two resolved data lines A and B, the two returning
marker lines, the two ordinary guards and the B reader.
Use a **single** A calendar against any number of
members of B. A knows X, how many slots it has available.
It can compute X by a local count, or know X as a
property of its query. Nobody receives X as a separate
report. Keep exactly one TX bit per member per slot and
no RX. Use unified commands but change the first data
date, which is an extra information channel. Measure
this cost and keep the earlier simultaneous version as
a control.

Take n ≥ 2 and stride p ≥ 4. Start B at the public date.
Delay all of A by δ between 0 and p−1. Use

    LOW A = p(n+1),    HIGH A = p(n−1)
    LOW B = pn,        HIGH B = pn
    period = 2pn+1,    guard LOW = 1, HIGH = p−3.

Under affirmative votes the release intervals in a
period are [δ,p(n+1)+δ) and [pn,2pn). During joint
slots the two exclusive lengths are pn−δ and
p(n−1)−δ. Check whether charges remain

    C = nh + (n+1)a,      E = (n−1)h + nb,

including the transition between any two consecutive
slots and the handoff to the two return signals.
Expect c = T+δ+p(L−C), e = c+5+p(R−E) with the
[original credits](collective-overlap.md#returning-both-counters-without-another-data-word)
L,R. A arrives late at the final halt as well, exposing
its date to the first guard during readout.

### What to put on the phase

Use δ = floor(X/n) modulo p. With M = 2n²−1 and
D = 2nE−2(n−1)C let d₀,s₀ be the quotient and
remainder of D by M. If s = b+a = s₀+uM then

    d = b−a = d₀−u
    a = (s₀−d₀)/2 + n²u
    X = (C−a)/n = X₀−nu.

Thus floor(X₀/n)−δ modulo p should recover u for
**g < pM** even when the old decoder returns a
different possible histogram. Try proving the
limit is exact using p copies of the old alias.
Also test an upper bound allowing any p labels
and arbitrary side computation given just the bills
and one label. An obstruction in that comparison
might need a large *fiber* of the charge map instead
of a single pair of indistinguishable histograms.

Predict usable g of at least 2,978 at p=4 and n=21,
and at least 5,060 at p=21 and n=11. Search all
representable timings. Include one negative control
showing a silent error on moving one packet date.
Try keeping the packet schedule fixed after the
first refill. A stronger goal is to avoid the local
count and work for many-to-many comparisons. Treat
that as a distinct problem. A maximum of private
dates has no reason to describe a joint intersection.

### Costs and comparison

Count the launch digit, local processing of X,
precise observation of absolute time and any extra
synchronization. Hold the words, nets, private payload,
credits and all but the first TX date fixed in a
control. Include the full elapsed time. Compare
with sending the marginal explicitly and with
reading the two wires into a collector. Also compare
with a third guard. The limit on a length field is
separate from the number of possible answers or
the total time of the experiment.

[Same local limits](collective-protocols.md#initial-allocation).
One local search at a time, 1.95 million live records
per partition, up to 20 minutes of single-thread host
search, 100 million raw clocks for recurrence tests.
Use fresh attempts under `build/collective/`. Allow
a further 25 million chip edges in source-only pilots.
Record costs and failures before any RTL or gate replay.
No physical timing conclusion.

### Stronger comparison to test

For arbitrary per-position charges in [0,k]² and
any p labels at the end, predict the exact limit

    g < p(k²+(k−1)²),    k ≥ 3, p ≥ 1.

Stretch the first additive collision to p+1 different
splits with the same bills. For sufficiency take
C = (k,0,k−1,0) and E = (k−1,k,0,0). A primitive
shift of the four bins should change X by exactly
k even though the bills do not change. Try using
floor(X/k) modulo p. This comparison would even
let a preprocessor look at the entire calendar when
choosing the extra label in the converse. It does
not imply these particular prices are implementable
by a pair of mutually exclusive predicates.

## The multiplier is exact

One extra label in a p-element alphabet multiplies the
threshold by **exactly p**, even against a preprocessor
that can see both calendars. For k ≥ 3 take any pair
of additive prices with each entry in [0,k]. For n ≥ 2
take the fixed overlap prices. The [two theorems](../../Pinwheel/Collective/HistogramDigit.lean)
give, respectively,

| Prices | Recovery of every histogram is possible exactly when |
| --- | --- |
| Best pair in the square | g < p(k²+(k−1)²) |
| Fixed short overlap | g < p(2n²−1) |

The [reason for the upper bound](../../Pinwheel/Collective/HistogramLabels.lean)
is independent of these particular prices. Suppose U,V
first collide at m. At g ≥ pm take i copies of U and
p−i of V, for i from 0 to p. Pad with g−pm empty slots.
Every bill is the same and all p+1 answers differ.
Even assigning a label after computing the entire result
cannot suffice.

For the converse consider differences (h,b,a,z) of
histograms with equal bills. Write K for the threshold
without labels. In the optimal square construction we
obtain

    h+z = K(z−h),    h+a = −k(z−h).

In the overlap construction we obtain

    h+z = K(b−a),    h+a = n(b−a).

Equality of the two local labels makes the multiplier
of K divisible by p. But |h+z| ≤ g < pK forces it to
be zero, which forces every difference to vanish. One
pool's local marginal thus meets the upper bound for
an all-seeing encoder. These results concern decodability
with the label supplied. Realizing that label on the same
wires and recovering it in the presence of jitter are
further questions.

### Keep the residue

[Unfolding](../../Pinwheel/Collective/HistogramUnfold.lean)
checks the predicted decoder including negative quotients.
Compute δ from (c−T) mod p. Let u be the least
nonnegative residue of floor(X₀/n)−δ modulo p.
Recover s = s₀+uM and d = d₀−u, then recover the four
bins. This works even with an independent delay of
0 to p−1 clocks in the interval from c to e. A delay
in the interval to c can now change the answer.

[The slot theorem](../../Pinwheel/Collective/HistogramSpread.lean)
derives the two prices from the proposed raw release
intervals. Because δ < p neither exclusive pulse loses
a hit. The left guard exits fully eligible. The right
guard has at most δ ticks of recovery, well before
its next release. [Composition](../../Pinwheel/Collective/HistogramPhase.lean)
then establishes both prices for arbitrarily many slots
and decodes from the two proposed stop equations.
This argument still assumes the intervals and the
readout equations. The original START-to-halt proof
uses other pulse widths.
