# How much does the shape of a summary matter?

Opened at `31783546` for the [window problem](collective-options.md).
Across all possible participants, the electrical interaction
is idempotent, symmetric and associative. Ask what remains
of the meet law if a device can read and interpret the
**whole history** of an interaction.

## Keep the same task, vary the contract

Call two inputs equivalent if they agree on the answer after
every continuation by other inputs. This is the familiar
distinguishability test, as in the footprint of a network cut
in [Appuswamy et al., Definition 1.5](https://arxiv.org/pdf/0912.2820#page=3).
Compare three models on the reduced ordered set of summaries.

1. **Canonical code.** A private code, resolved coordinate
   by coordinate with minimum, must give the exact same code
   as re-encoding the pooled summary. It can be handed to
   another stage directly.
2. **Decodable code.** Use a single common encoder for an
   arbitrary nonempty finite number of participants. The
   only observations are the coordinate minima. The reader
   can now use any decoder. It need only give one Boolean
   answer. It has no private inputs. Can this be cheaper
   even allowing *arbitrary* fixed encoders in both cases?
3. **Interactive binary conversation.** The whole prior
   transcript may change the next speaker and the bit
   they send. Take two participants and charge every
   worst-case bit. See [the separate test](collective-formulas.md).

In each of the first two models compare two levels per
coordinate with an arbitrary finite number of ordered
event times. Count coordinates and the number of levels.
Include the cost of transmitting those levels in clocks
when converting the abstract model to a protocol.

## Prediction

For a finite reduced meet system, try to prove that the
second cost is exactly the smallest dimension of an
**order embedding** in a product of chains. If every
coordinate has t values this is the classical t-dimension,
see [Lewis and Souza, page 2](https://arxiv.org/pdf/2001.08549#page=2).
An embedding would suffice by looking for the greatest
summary whose code lies below the received vector.
Conversely take, for each summary x, the minima of the
encodings of **all summaries above x**. Even if the
original encoder has no order property, try to prove
that these derived codewords reflect order by extending
an experiment with any distinguishing continuation.

The first cost should require preserving meets as well
as order. A binary coordinate accepting a nonempty set
of summaries must be a principal filter. More time levels
allow several nested filters on one wire. Check how many
incomparable tests this forces, especially the contribution
of join-irreducible elements.

### An exponential separation to test

Let N ≥ 1, k ≥ 2 and m ≥ 1. One local requirement is
a Boolean cube of m options under intersection with
a new bottom meaning waiver. Form a product of k such
requirements. An entirely waived window guarantees
success for any continuation. Across N windows this
suggests collapsing **all** tables with some all-waived
window to one bottom element. Other tables stay distinct.
Denote the resulting ordered set by C.

| Contract | Binary coordinates | Up to three levels each |
|---|---:|---:|
| Canonical | (1+Nm) k^N | Nm k^N |
| Decodable | Nk(m+1) | Nkm |

Predict that extra levels beyond three do not help in
either case. For the canonical lower bounds inspect the
k^N minimal active tables with one demanded requirement
and no options in each window. Above each one, turn on
one option in one of the windows. Are these the only
other join-irreducibles? Try using just these tests as a
code, pairing a test with a stronger one on a single
ternary coordinate.

For the decodable binary cost try counting exclusions.
Each minimal table has N demanded positions. It must be
separated from the N maximal tables omitting one of those
demands. If a bit separates r of the positions, how many
minimal tables can it serve? Separately, every bit turning
on anywhere on a minimal table is already high at the
point with every demand active and no options. Use the
entire Boolean interval above this point to force the
option bits. For many-level chains use the one-option
versus all-but-one comparisons. Test whether the early
and late grants in the proposed experiment attain both
decoded bounds under their respective cost units.

These are hypotheses for exact zero-error calculations.
Do not apply arbitrary-population lower bounds to a
fixed pair or to adaptive protocols. Use the
[local resource limits](collective-options.md#proposed-pin-experiment)
and small counterexamples to challenge the claims.

## The order test is exact

[PoolingOrder](../../Pinwheel/Collective/PoolingOrder.lean)
and [PoolingEmbed](../../Pinwheel/Collective/PoolingEmbed.lean)
prove the equivalence above. Use the carrier of summaries
directly as the set of possible private inputs. For a finite
carrier a nonempty population can be represented by its
support. Duplicates are immaterial. The observation in one
coordinate is represented by all its lower thresholds.
They are equivalent to knowing the minimum.

The only decoding assumption is that populations with
identical observations have the same Boolean answer.
This is equivalent to the existence of some decoder on
reachable vectors. The proof exploits closure under
**adjoining the same new participant**. If two populations
had the same vector, adding z to both preserves equality of
observations. Therefore the two pooled summaries must agree
after meeting with every z. On a reduced system this forces
the summaries themselves to be equal.

For an arbitrary correct encoding e take d(x) to be the
coordinatewise minimum of e(y) over all y ≥ x. This
construction costs no additional levels. It is monotone.
If d(x) ≤ d(y), adding all subjects above y to those above
x has no effect on the vector. Hence their two summaries
x and x∧y coincide and x ≤ y. So d embeds the order.
Conversely an embedding lets us test every lower bound
of the population, hence recover its greatest lower
bound and in particular the answer. This argument
concerns possible codes and has no decoder time bound.

A reduction from a larger set of raw inputs can use
representatives, provided every summary is attained and
the summary of a pooled input is the meet of the
individual summaries. Those obligations remain to be
checked for a particular application.
