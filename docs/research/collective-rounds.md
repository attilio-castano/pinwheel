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
