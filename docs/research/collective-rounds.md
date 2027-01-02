# Feedback as a communication resource

What does the ability to **change the next pulse** buy
even if local computation is free? Compare to the
[clocked deadline](collective-strobes.md) and
[binary conversation](collective-compatibility.md) tests.

Let q parties send OR words to an independent listener.
A batch of B bits consists of B simultaneous Boolean
functions per party, including any local preprocessing,
observed as B wired ORs. All parties know the result
before the next batch. Encoders, batch widths and
stopping can depend on all the earlier batches. Include
all information-bearing silence or timing in the words.
Everything deterministic. No private decoder side input.

## Prediction before proof

For m columns give each party numbers in 0,…,n−1.
Read the m column maxima. Also try weaker answers,
the histogram, their sum, or just **the parity of
their sum**. Each changes if any single maximum goes
up by one while all others stay fixed.

In one batch predict a lower bound min(q,m(n−1))
even on parity. A unary ballot uses m(n−1).
With R batches, try

    L(1,t) = t
    L(r+1,t) = L(r,1) + … + L(r,t)
    L(r,t) = binomial(t+r−1,r).

Conjecture a lower bound min(q,mt) whenever n>L(R,t).
For R fixed and q sufficiently large this gives
order m·n^(1/R). Compare with radix search for each
maximum. With alphabet size k and R digits it needs
mR(k−1) OR bits. Within a digit each party sends
thermometer code if its earlier digits agree with
the common maximum, zero otherwise. Leading zeros
permit n≤k^R. With binary digits this is arbitration.

### Argument to test

Restrict each private offer to zero or a rise on
**one** column. Freeze a party as soon as needed to
keep an observed bit high. Earlier frozen parties
stay fixed. Maintain a guaranteed attained lower value
per coordinate and a remaining range of independent
offers for the unfrozen parties.

Give each column with price t a budget of L(R,t)
steps. If R>1 look only L(R−1,t) steps up the column.
If a free party could make a new bit high within one
of these windows, freeze it there, spend one price unit
on that column if necessary, and move its window up.
The decrease L(R,t)−L(R,t−1) is exactly the room needed
to do this. Freezing a zero bid or a bit already paid
for must also be handled. Iterate *within* this batch
until remaining free parties cannot alter the result.
Then retain the new windows for the next batch.
For R=1 use width one on every positive price
column. If any price remains at the end, a free party
can change the answer. Include a proof of the finite
budget, residual input contract and all branch choices.

### The matching case

The drop count does not change on every single rise.
Try the separate [context argument](collective-strobes.md#what-has-to-go-down-that-wire).
Reserve one team for the final context. Pick at most
one neutral witness per initially high bit among the
remaining parties. Keep them permanently neutral. A
fresh team taking the next step must then add a bit,
since its old neutral bits cannot disappear. This
suggests min(q−1,m²) slots, even with heterogeneous
encoders. With two monotone encoders only one needs
to walk along the whole chain.

## Scope

First mathematical arguments and small exhaustive
tests under the [usual limits](collective-protocols.md#initial-allocation).
Up to 20 minutes single thread, two million live
states per partition and 50 million small transitions.
Compare powers and arbitrary alphabet sizes, equality
cases and model restrictions. Count the actual costs
of a [physical program for binary arbitration](collective-arbitration.md)
separately. No claim that an abstract lower bound on
slots applies unchanged to an interactive wire.

## How many parties need to be fixed

[Rounds.budget](../../Pinwheel/Collective/RoundsTree.lean)
proves the conjectured bound for every predicate that
must separate inputs with adjacent sums of maxima.
`Rounds.parity` specializes it to parity itself.
It handles any allocation of a worst-path budget
between the rounds. The cap on rounds counts
**batches**, with arbitrarily many public OR bits
per batch. Bits within a batch cannot use each
other's outcomes. Each has a different arbitrary
local function for every sender. The output can
use the entire transcript.

Use L(0,t)=min(t,1). The [Lean recurrence](../../Pinwheel/Collective/RoundsBudget.lean)
above gives L(1,t)=t and Pascal's rule gives the
stated binomial for positive r. The [residual
box](../../Pinwheel/Collective/RoundsBox.lean) holds a
maximum per column supported by the fixed parties,
with zero as baseline. Its price t makes any
singleton offer up through that maximum plus L(R,t)
available to **each** free party. Other fixed values
can have been used to answer earlier polls.

* Within a batch, look for a still unconfirmed bit
  that can be set using one shorter window. Fix one
  free party on the corresponding private input.
  The party can also confirm other bits by doing this.
  Decrease one affected price by at most one. The
  [calculation](../../Pinwheel/Collective/RoundsMove.lean)
  uses the full price interval even when that offer
  does not move the maximum.
* Reconsider the unconfirmed bits in the shifted
  windows until none can be set. Every remaining
  one in the transcript now has a fixed supporter.
  Every remaining zero stays zero for all free
  parties in the new windows. This is a [whole
  simultaneous response](../../Pinwheel/Collective/RoundsObserve.lean).
  At most B parties and B units of price were spent.
* At a leaf with both resources left, give all the
  free parties zero. Then [raise just one column](../../Pinwheel/Collective/RoundsAdjacent.lean)
  by one with one party. Both inputs fit all previous
  responses. Even parity changes.

This is a worst-case bound on an independent listener.
It includes neither setup nor clocks used only locally.
A private input already at the decoder, observations
of who drove, randomization or additional analog
measurements would require different arguments. The
physical circuit below can reuse observed bits between
pulses, so the one-shot lower bound is a comparison
with a more restricted implementation.

## Stronger one-shot test at moderate fan-in

The min(q,…) bound becomes weak when each number
has many digits. Try a chain of *partial* bus
transcripts. Reserve one unused party to probe the
maxima of any first p≤q−1 participants. In each
column give those p participants weakly increasing
numbers. The OR of just the first i words must
determine **every** maximum so far. Otherwise use
the spare party to test the unknown threshold.
For example its raising one coordinate from t to t+1
changes parity exactly if the previous maximum there
was at most t. The other coordinates need no change.
No probe needs to occur in the real protocol.

These partial transcripts are nested even if all
local encoders are arbitrary. One bit can first
appear on one of p turns or stay zero. Predict

    (p+1)^B ≥ binomial(n+p−1,p)^m ≥ floor(n/p)^(mp).

The simpler bound assigns disjoint bands to the
participants. Seek a checked proof and price when
[arbitration](collective-arbitration.md) beats this
stronger comparison including all startup, TX,
parameter, drain and readout clocks. Use the same
mathematical scope and comparison limits as above.

## 4,429 positions for one bit

Both bounds hold. The proof uses the very same L in
two ways. L(p,n) is the [number of weakly increasing
sequences](../../Pinwheel/Collective/RoundsPath.lean)
of length p from n levels. For p,n positive,
strip the first zero from sequences beginning with
zero, or subtract one throughout the sequences
beginning at a positive value. This gives the same
addition rule and boundary values. For counting,
an injection from L(p,n) choices suffices.

Fix the first p parties, in the same order for every
column. Consider any two [partial words](../../Pinwheel/Collective/RoundsPartial.lean)
up through i with different maxima x<y at j. Fill
**all** later parties with y−1 at j and n−1 elsewhere.
[Exactly one unit](../../Pinwheel/Collective/RoundsProbe.lean)
now separates the sums. So equal partial words require
equal maxima, even though those words need never be
observed during the run.

Each bit of the first p partial words is a sequence
of zeros followed by ones. The number of zeros is
a digit from 0 to p. There are (p+1)^B possible
sequences of partial observations. On increasing
columns they recover every coordinate by the last
argument. [Rounds.staircase](../../Pinwheel/Collective/RoundsChain.lean)
proves L(p,n)^m ≤ (p+1)^B. The disjoint-band version
`bandCost` works for any w with 0<w and wp≤n. The
lower bound then only needs w^(pm).

For two 48-bit offers per party, 512 parties and
one answer equal to the XOR of the two winning low
bits, choose p=511 and w=2^39. This gives

    39 · 511 · 2 ≤ 9 B,     B ≥ 4,429.

[The numerical theorem](../../Pinwheel/Collective/RoundsChain.lean)
uses just those two powers. The predicate is defined
on **all** pairs of unsigned 48-bit numbers. The bit
can change when the winner changes even if the
same number of parties have each low bit.

Compare this to one public return wire in the
[repeated arbitration test](collective-arbitration.md).
There all signals from this wire are free to change
future contributions. Additional common strobes
must be input independent. A time-dependent one-shot
scheme with just the one binary waveform and no
feedback still pays B if the whole timed wave
counts as B observations. A private clock, any
number of extra silent local devices and an arbitrary
decoding algorithm are already free in that bound.
A second public data line, private side information,
unpriced timing, a promise on the data or a host
taking part in the calculation can change the result.

### Recovering the host bound without a large search

The [panel pilot](collective-arbitration.md#512-parties-through-the-source-model)
calculated 4,592 for the full path count. To close the
arithmetic in Lean try the inequality n^p ≤ p! L(p,n).
It says sorting a column loses at most the order of
its p entries. Prove it directly from the recurrence
by summing the inequality

    (t+1)^(p+1) ≤ t^(p+1) + (p+1)(t+1)^p.

At p=511 use a small kernel computation on 511!
and one more power of two. Avoid unrolling L on
a 48-bit range. Compare with the disjoint bands above.
This is the same one-batch model.

### 4,592 is certified

[Rounds.panel](../../Pinwheel/Collective/RoundsFactorial.lean)
recovers 4,592 directly. The step inequality above
is inductive on the exponent, and the sum uses the
same recurrence for L. The kernel checks the small
remaining number (511!)² < 2^7737. Consequently

    2^(48·511·2) ≤ (511!)² · 512^B < 2^(7737+9B)
    49056 < 7737+9B
    B ≥ 4592.

This suffices to match the host's lower-bound
calculation. It does not prove achievability at
4,592. Checked by `rounds-proof-12`.
