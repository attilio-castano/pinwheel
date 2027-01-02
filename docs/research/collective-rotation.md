# Is an extra bit of state worth a round?

Opened at `65828b91` after the [closure criterion](collective-closures.md#interpolating-a-trace).
The outward and return trip can compute any closure,
even a nonlinear one. Every act of communication can
add information and nothing can be forgotten. Try the
following small test of this model's limitations.

## One hop, exactly

There are n visible positions on a directed ring, n≥3.
For every possible seed S we want the response

```text
                  S ∪ successor(S)
```

Everyone lit stays lit and lights the next person. That
person must not immediately pass on the signal. A direct
synchronous circuit can of course do this with old and
new values. On the outward-and-return closure circuit,
all the outputs of an individual round are themselves
fixed points. This can let a pulse leak two hops, even
if we try to do the transfers in a clever order.

Permit h rounds of **any** extensive, monotone, idempotent
operators on all n+s bits. They may differ arbitrarily
between rounds. No intermediate observation or change
of program depending on the seed. Start the extra s
positions at zero. Their final values are unrestricted.
All intermediate signals of a context disappear within
the round. No hidden state can carry information across
a boundary. Charge the dimension of the context separately.

Predict an exact threshold

```text
                possible   iff   s (h−1) ≥ n.
```

Hence even an unbounded sequence with no extra state
would fail. A single bit would suffice at n+1 rounds.

For context, studies of [sequentialization cost](https://arxiv.org/abs/1803.00438)
and [additional automata under block-sequential updates](https://arxiv.org/abs/1702.03101)
also compare parallel semantics and extra state. Their
update disciplines differ from our whole-bank closure
rounds. No general lower bound on Pinwheel, PIO, PRU,
ordinary Boolean circuits or automata is intended.

## Attack and falsification

1. For each singleton input i record the first time
   a(i) when its successor lights. No such time can
   equal one. If it did, the fixed point already
   contains that successor and must contain everything
   the round would do to the successor alone. Later
   monotonicity would propagate an illegal second hop.
2. At a break where the incoming edge fires no later
   than i's own edge, compare the singleton i with
   the largest seed that may not light the successor,
   namely everything except i and its successor.
   Try forcing a distinguishing hidden bit. Look for
   the possibility of reusing one bit at two breaks.
3. Sum the differences a(predecessor(i))−a(i)
   around the ring. They telescope. If each break
   needs an exclusive extra bit, the remaining times
   should force the product bound.
4. Try attaining it by copying one point of each
   block in round one, then sweeping all blocks
   simultaneously in reverse. Protect the case where
   a block has length one and the final block is short.
   Realize the construction with a sparse incidence
   list. Target n+s columns and at most 2(n+s) taps
   including all static and programmable connections.

Seek a Lean argument for arbitrary n,s,h and independent
checks by generating actual contexts. Keep the
[closure study](collective-closures.md) resource limits.
No change to a machine word or physical design.

## Exact result

[Rotation.law](../../Pinwheel/Collective/RotationLaw.lean)
proves the predicted equivalence for every n≥3. The
upper bound fixes **one possible extra input per group**
before the initial seed is known. The lower bound even
allows an arbitrary constant initial pattern on the extra
bits. Visible positions have their given initial values,
and the answer is the visible state itself. An external
decoder cannot carry the input or interpret a different
encoding in this comparison.

| Ring of twelve | Minimum rounds | Construction |
|---|---:|---:|
| No extra bits | Impossible | — |
| 1 | 13 | 13 groups, ≤26 taps |
| 2 | 7 | 14 groups, ≤28 taps |
| 3 | 5 | 15 groups, ≤30 taps |
| 4 | 4 | 16 groups, ≤32 taps |
| 12 | 2 | 24 groups, ≤48 taps |

Lengths one and two are exceptions. Identity suffices
for one. On two positions a contact between them already
is a closure. Nothing in the proof prevents ordinary
synchronous updates with separate old and new state.

### Why storing just one bit changes possibility

Use the [interpolation property](collective-closures.md#interpolating-a-trace).
If a state before a round is contained in another
example's state after that round, its own output must
also be contained there. Inclusion at the same time is
preserved for the rest of the program. Write i+ for
successor, i++ for its successor and let U_j(X) include
hidden bits after j rounds.

1. On seed {i} let t_i be the number of rounds *before*
   the first delivery to i+. This is a number from 1
   to h−1. If delivery happened in round one, the output
   would contain the initial state of seed {i+}, even on
   the hidden positions. Thus all later results for seed
   {i} would include those for {i+}, forcing i++.
   [Model](../../Pinwheel/Collective/RotationModel.lean)
   and [Time](../../Pinwheel/Collective/RotationTime.lean)
   prove these claims.
2. Call i a break if t_i ≤ t_(i+). At the moment i+
   must transmit, consider the seed Y containing every
   visible position except i+ and i++. It contains i,
   so by then it has gained i+. It can never light i++.
   The singleton {i+} still has only i+ visible just
   before sending, and will light i++ next. Interpolation
   requires a hidden bit present on that singleton
   **before** sending and absent on Y **after** that
   round. Otherwise the singleton's whole output would
   be included in Y's output.
3. [Separate](../../Pinwheel/Collective/RotationSeparate.lean)
   proves these marks distinct. Suppose the same bit
   marks sources v and w with t_v ≤ t_w. The larger
   comparison seed for w must exclude v or it would
   gain this bit by monotonicity. Thus v=w+ for distinct
   sources. But v needed the bit because w handed off
   no later than v. So the two times coincide. Reverse
   the argument to get w=v+, an excluded two-cycle.
   This reasoning even rules out reusing a bit across
   disjoint components.
4. Each non-break has 1+t_(i+) ≤ t_i. At a break,
   adding h−1 on the right suffices. Sum over i and
   cancel the times, since successor permutes them.
   [Limit](../../Pinwheel/Collective/RotationLimit.lean)
   gets n ≤ (h−1)·number of breaks ≤ (h−1)s. This
   lower bound holds on any permutation with no fixed
   point or two-cycle. The exact upper bound here is
   for one ring.

### The attaining program

Split at multiples of p=h−1. Copy the first position
of each block to its own extra bit in the first round.
In the next p rounds visit offsets p−1 down to zero
in every block at once. Send to the successor from the
visible position, except at offset zero where the copy
supplies the original value. A position that is not
a block head has not yet received anything when it
sends. Block heads can already have received a signal
and the saved value prevents a leak. No two actions in
a round form a two-hop path. [Blocks](../../Pinwheel/Collective/RotationBlocks.lean)
and [Sweep](../../Pinwheel/Collective/RotationSweep.lean)
cover the wrap, a short final block and blocks of size
one, with the exact time of every delivery.

To realize each step by a context, assign each possible
destination its own group. Keep a permanent incidence
to itself. When a transfer is wanted, connect the sender
to that same group too. Its own group protects each
untouched position. A recipient is never also sending
in the same step. It belongs only to its own group and
either member is sufficient to select it.
[One](../../Pinwheel/Collective/RotationOne.lean) and
[Circuit](../../Pinwheel/Collective/RotationCircuit.lean)
prove this implementation. Each extra input has a fixed
source throughout the program. This matters when counting
physical permission lines. It is still necessary to
implement the two passes, clocks and clearing separately.
