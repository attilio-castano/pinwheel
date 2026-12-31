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
