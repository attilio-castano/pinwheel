# Can the outputs be programmed independently?

[The order on strides](collective-blocks.md#which-observers-always-agree-on-a-bound)
looks like an obstacle to sending two answers to
different recipients on the same wire. But ordering
the absolute results may still allow independent
**differences**. Explore this as an interaction
language. Use only the current TX and ordinary
guards. No new instruction.

## Prediction before testing

Give every frame at least K final open positions.
Place a blackout of length g at its beginning.
All observers at strides 1 through K reset at the
end of the frame, including the sub-symbol timing
state. The observer at stride d counts ceil(g/d)
hits and a known time budget minus d steps per
hit. Several participants sending prefixes give
the **maximum** length. Across all frames this
should compute a transform of a histogram of maxima.
Try inverting the transform for g in [1,K] and
exhibit an ambiguity beyond that range.

Extending a positive g to g+1 at fixed frame length
costs one extra hit exactly at divisors of g. To
alter **only** observer r, take one frame for each
divisor e of r with nonzero μ(r/e). Here μ is the
number theoretic Möbius function. Extend length e
to e+1 on one side of a comparison if the coefficient
is positive and on the other if negative. The change
seen by observer d is

    Σ(d | e | r) μ(r/e) = [d = r].

This should be true for all d from 1 to K, including
nondivisors of r. Test the endpoint r=K using length
K+1. The shared open tail should prevent a change
in phase from coupling the frames. At K=64 up to
eight altered slots should isolate any one observer.
Find a lower bound on changes under this encoding.
Try all 64 **independently controlled** outputs on
one ballot. Charge fixed work, wire bits, drain and
host transactions. There is no secrecy or information
rate claim.

The signed changes are the interesting part for
collectives. A positive extension is easy if **any**
sender can request it. What local protocol can
supply the corresponding negative changes? Explore
which Boolean functions or integer linear combinations
can be compiled without knowing the other inputs.
Try separating a vector of joint queries on the
same net. State the size and limitations, including
the cost of learning results in another device.

## Scope

Keep the [current limits](collective-protocols.md#initial-allocation).
Allow 20 minutes of single-thread host checks, 1.9
million live states per partition, and 100 million
raw guard ticks. Compare with an arbitrary-precision
integer reference including all signs. Test worst
cases and collisions with distorted and missing
support. Register concrete public cases only after
a host result. No RTL changes.

### Signed private offers

Let R be a conjunction of m private predicates. To
add one hit when R fails, extend one frame whenever
any participant fails. To add it when R holds,
partition failure by the first failed predicate.
Each part is a conjunction of private conditions.
Extend one frame for each **missed** part. Their
total is m−1+R. No participant needs the index of
the first failure. This suggests a cost of m for
one sign and 1 for the other. Check a lower bound
using the m single-failure inputs and their pairs.
Compile rectangle sums into multiple observers.
Compare with interpolation of a whole truth table,
including the cost of communicating the inputs and
a possible direct protocol for each individual output.

A direct application would use only the upper half
of the receivers. In [matching by deadlines](collective-deadlines.md)
each hit count then already answers a cumulative query.
Try connecting the timing results directly to a second
vote without inverting the transform.

## A compositional cost

Use a list of blackout lengths g. A frame has W slots.
Assume 0<d and g+d≤W for every g. The bill at period d
is the sum of ceil(g/d) over the list. [The frame
laws](../../Pinwheel/Collective/SpectrumFrames.lean)
give exactly this hit count, additivity on concatenation
and the effect of increasing any single g, including
zero. [Pooling](../../Pinwheel/Collective/SpectrumPool.lean)
commutes with taking pointwise maxima of local lengths.

For a nonempty list with Wn slots, exact taps on the data
wire and a [ballot](../../Pinwheel/Collective/SampleLineBank.lean)
with first data at t and minimum sender skew δ, allow
M **strictly greater** than the bill H. Under the
observer's accepted start, early eligibility and duty
hypotheses, its terminal marker [fetch](../../Pinwheel/Collective/SpectrumStop.lean)
is at

    t + 4Wn + 4d(M−H) + δ − encoded_LOW.

This only needs one spare hit. The older sufficient
condition Wn ≤ dM can waste credits on a sparse input.
The [same guard proof](../../Pinwheel/Collective/CadenceDrain.lean)
now uses the exact inequality. The [whole-duration
interface](../../Pinwheel/Collective/CadenceTogether.lean)
remains a corollary. START acceptance, no interference
and the TX timing model are still assumptions.
