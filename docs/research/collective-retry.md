# What difference can one transition make?

## Question and comparison

[One repeated guard](collective-cycle.md) cannot exchange two
phases while leaving a third fixed. The [crossed pair](collective-feedback.md)
can. Which part of the guard rule would need to change to recover
that freedom on one stream? Start at `8a58f805`. Use the binary
phase rule and identical pre-edge sampling. When the next test
is still one tick away and the raw sample would **fail**, set
the phase to two. The normal rule sets it to zero.

Think of repeating two clocks of low, using the existing low
countdown, immediately before entering wait. The ordinary eligible
test and match cost stay unchanged. Check whether this one change
allows every map on k phases with stride k+1. Test the cost of
leaving no spare phase, using a one-clock hold instead, and
retaining the existing rule. Keep the entry, engine, instruction
encoding, simulation fixtures and physical flows untouched. This
is a mathematical comparison with a hypothetical guard.

## Test plan

Let A denote a passing tick and B a failing tick. Try two frames
of k clocks each, `P` containing k passes and `R` containing a
miss only in the last position. Try replacing RR by PR and RRR
by PPR. Check all starting phases 0 through k−1, the spare k,
elapsed time, exact credit use and preservation of the frame
boundary. Seek conditional words with the same charges and
duration, and a compositional construction for arbitrary functions.
Try to minimize the common frame count at k=5 by exact search,
with a constant charge and with the credit constraint relaxed.
Count program bits, guard ticks, selector wires, startup and
observable state. Compare the precise contracts with the crossed
pair, including cases where the pair does more.

Check the conjectures with direct raw execution, a separately
derived frame action and Lean. Test whether an existing TX
instruction plus a tied output can generate a frame with only one
variable tick. Verify ideal pins if possible. Treat the change
as a model outside the existing RTL. A branch in the low phase
can affect loading and critical paths. No area, frequency, power
or compatibility claims.

Use the [local limits](collective-protocols.md#initial-allocation)
and separate tags under `build/collective/`. Budget single-process
small graphs up to two million states, deterministic tests through
the finite duration range, proof builds and an optional short
TX waveform replay from the existing [500,000 edge allocation](collective-weights.md#experiment).
Stop or split searches at the size cap, resource pressure or an
unexpected disagreement. No simulator time for a modified chip.

## Context and stronger target

The abstract one-spare idea has precedent.
[McAlister, Stephen and Vernitski, page 2](https://doi.org/10.1017/S0013091500000511)
give a two-generator embedding for the full transformation
semigroup, using a cycle and a map combining an exchange with
a collapse. They treat partial bijections separately in their
main theorem. We require the controls to come from one particular
change to a countdown on a clocked pin. Each choice also has to
work with fixed clocks, finite credits and two ordered TX words.
The raw transformations in the experiment are a rotation and a
modified saturating predecessor. Source checked 2026-12-30 UTC.

The three choices at `58a3f8b0` have an additional property.
In order of their passing samples the three words are nested.
Try programming any two maps independently with just one
unanimity decision, identical widths and a fixed number of
matches. Use the same checks and limits. Also test whether a
program with nonuniform match counts can still return the final
phase and total spend through its stop time.

### Compact five-state choices

Measure single-word and pair costs separately for k=5 in the
one-bit-per-frame model. Use the same five starting phases, spare,
clock, bit polarity, identical charge on every input and exact
common duration. For a pair, require every bit of the first word
to be at most the corresponding bit of the second, in logical
pass polarity. Include pairs of permutations, pairs involving
mergers and all pairs with a fixed identity alternative.

A short time can be tested by using operations on neighboring
states directly in a rotating coordinate system. Omit the join
across the cut between 4 and 0 until its cost is understood. If
a proposed construction cannot cover all targets, retain the
missing set or an example and test more general words. For
lower bounds, pruning a permutation search to distinct images
is safe. Pruning physical swaps that cross the cut needs a
proof or independent check.

Keep the existing graph cap. For whole-pair coverage partition
by the input equalities of each map. Once two inputs coincide
they cannot separate again. Each fixed pair of partitions
leaves at most 120² distinct injective assignments of their
respective blocks. Use bounded local partitions and compact
receipts, with fresh tags for partial trials. Check original
raw actions on the selected programs. No new simulations for
the modified rule.

### After a fixed bill

The five-state search gives a second question at `04d39b2c`.
Can the same controller change its price according to the state
and the collective decision? Compare with the
[crossed pair's law](collective-choice.md). Seek a theorem for
all k ≥ 3, with one signed charge per start per alternative, up
to one additive constant common to the entire pair of words.
Try preserving all k distinctions, then letting just one map
merge two states. Include a bound for any finite library with
the same width and base price for every command.

For distinguishable phases, follow the missing physical phase
through a string of passes. Test whether a full turn of k+1
passes is the only way to change the **total** charge relative
to the regular rotation. For construction, try losing exactly
one match at a prescribed state, then moving that loss to a
different input according to the selected program. Try to
factor a merge out of the target so that a later price affects
only one alternative. Include exact and one-sided counterexamples,
check emitted words at raw ticks, and prove the algebraic claims
in Lean where possible. Keep the same size, host and simulator
limits. These experiments still concern the proposed rule only.

## A change in the set of possible computations

At raw phase q=0 a pass spends one match and resets the phase to
k. A miss stays at zero. Positive phases count down. The only
departure from [the usual rule](collective-cycle.md) is at q=1
on a miss. The proposed phase goes to two. Simply holding at one
still cannot exchange adjacent states while keeping a third fixed.
That hold can be simulated by first merging phase 1 into 2 with
an ordinary word, then applying a normal miss. With the two-clock
retry, a miss merges phases 1 and 3. Consequently a permutation
of *all* k+1 phases can only use passes, so one spare is necessary.
[RetryBoundary](../../Pinwheel/Collective/RetryBoundary.lean)
checks both obstructions.

A frame contains k−1 passes followed by its flag. Write P for
flag 1 and R for flag 0. Columns below show (next phase, matches).

| Before | R | P |
| --- | --- | --- |
| q < k−1 | (q+1, 1) | (q+1, 1) |
| k−1 | (0, 0) | (k, 1) |
| k | (2, 0) | (0, 0) |

[Retry.framed and simulate](../../Pinwheel/Collective/Retry.lean)
derive these from the raw clocks. Use phases 0 through k−1 as
states. Consider three R flags. Every starting state rotates by
three modulo k. Replacing the middle R by P **merges output
1 into 2**. Replacing both leading R flags by P **exchanges
outputs 1 and 2**. The charges on each of the original paths
are identical across the three cases. Rotation before and after
puts this cell at any adjacent pair i,i+1 without crossing
the cut. Use k−2−i copies of R before and k−1+i after. The
result takes exactly 2k flags and 2k−2 matches per start.
[RetrySweep](../../Pinwheel/Collective/RetrySweep.lean) proves it
for all k ≥ 3.

Now compare the cells **000 ≤ 010 ≤ 110**, bit by bit.
The upper word can merge or exchange while the lower does
nothing. To change the lower alone, exchange in *both* words,
then exchange again in the upper and either merge or do
nothing in the lower. Merging the two just-exchanged states
erases their order. Compose these operations to implement
any two independent maps. [Adjacent](../../Pinwheel/Collective/Adjacent.lean)
bounds the cost of assigning one input at a time.
[Retry.program](../../Pinwheel/Collective/RetryOwners.lean)
gives a common width of 12k²(k−1) flags and a common charge
of 12k(k−1)². At k=5 that is 1,200 flags and 960 matches.
Only the payload is counted. Both fields fit 16 bits through
k=17 with room for one more match.

Each sender needs one private answer to choose the whole word.
The bits above mean **pass when 1**. On a physical active-low
test, send the complement of the lower word for yes, the
complement of the upper word for no. A wired AND produces
the lower program on unanimous yes and the upper otherwise,
after the receiver inverts the sampled level. All senders
share the same pair. They need no knowledge of the current
phase. No effect on any real chip is assumed here.

## What five states actually cost

Keep k=5, the same convention for the spare, and exactly one
programmable bit per five raw ticks. Count only complete frames.
The following are minimum **common widths** in that model.

| Goal | Flags | Raw clocks | Matches per start |
| --- | ---: | ---: | ---: |
| One arbitrary map | 23 | 115 | Variable |
| One arbitrary map at constant charge | 40 | 200 | 32 |
| Any ordered pair at one constant charge | 55 | 275 | 44 |

The Boolean question that selects the pair adds 15 flags to
the second row. It also gives a different operation from the
[crossed pair's 32-symbol option](collective-feedback.md).
That one selects a map against the identity, with two guards
and varying bills. It uses four guard ticks per symbol. In
particular one device with a modified rule need not be faster.
None of these numbers includes uploading a codebook, aligning
the start, setting the initial phase or reading the final result.

### Check a pair

Choose reversal on unanimity and transpose 2 and 3 on a veto.
The entire two-word payload, in pass polarity and first bit first,
is

```text
1100001100001101100000000011000001100110110000110011000
1100001100001101101101100011001101100110110000110011000
```

[examplePair](../../Pinwheel/Collective/RetryIndex.lean) checks
both. In general encode phase q after t flags as u=q+6(t−h)
where h counts matches. Every flag increments u by one.
On R add another max(0,(u mod 6)−3). Thus separate evidence for
position and credit can be carried in one integer.
[The two single-map tables](../../PinwheelWitness/Retry.lean)
are synthesized in Lean, with every proposed word checked
against the transition rule by kernel reduction.

### How to cover all pairs without listing ten million programs

At time t let coordinate x stand for phase (t+x) mod k with
⌊(t+x)/k⌋ misses. R is free to wait in these coordinates, though
the clocks and matching credits are real. PR and PPR at the right
offsets act as the one-way merge and exchange. Use the following
menu in [the compiler](../../scripts/collective/retry_routes.py).

| Start time mod k | Upper | Lower options |
| --- | --- | --- |
| k−1−j | 10 merges j into j+1 | 00, 10 |
| k−2−j | 110 exchanges j with j+1 | 000, 010, 110, also 100 to merge j+1 into j+2 if available |

Omit operations that cross the cut. An earlier arrival dominates
a later one since the machine can wait for any phase. Once two
inputs have the same image, every subsequent operation preserves
their equality. Group by the two partitions of input equalities
and process finer ones first. There are 52² groups of at most
120² nodes each for k=5. Keep a byte for the earliest arrival
and four bytes for one predecessor and its operation per target.
Any remaining time up to 55 is filled with R.

The verifier starts again from **raw ticks**, deriving the
actions independently on every coordinate for every starting
residue. Adding k to t preserves the starting phase and increases
the incoming and outgoing misses by one. It checks each of
9,765,624 non-root records against this table, requiring the
parent's time to decrease strictly. At time zero the only root
is the pair of identities. It also checks every padding length.
Thus each full route is certified by induction. A separate sample
replays complete words for every map in each position and every
latest arrival. This is an exhaustive Python check of the graph,
with a Lean checker for individual pairs. The search need only
be complete enough to give an upper bound.

### Why shorter libraries fail

[The relaxed search](../../scripts/collective/retry.py) keeps
every reachable tuple of phase images at each exact length.
A discarded duplicate has identical continuations. At 22 it
lacks just (3,4,3,1,2), and every earlier length misses at least
one map.

For the other two rows [the lower bound](../../scripts/collective/retry_bounds.py)
tests all R/P continuations, including moves across the cut and
intermediate visits to the spare. A path ending in a permutation
has distinct phases after every prefix. Track all five phases
**and** their accumulated misses. Of 982,799 such records over
widths 0 to 54, the first balanced reversal appears at 40. Also
mark every prefix capable of reaching a balanced reversal at
some width up to 54, and separately mark those that can reach
the middle exchange. The two backward sets have 8,847 and 40,970
entries respectively. In the forward pass on pairs, try 00, 01
and 11 at each step, retaining both marks. A solution must
survive. At no width do both targets occur together with
equal bills. This tests the original flags and makes no
assumption about which words are built out of adjacent moves.

Reproduce locally from the repository root. The last command
includes the larger pair audit. The searches work in memory.

```sh
python3.12 -B -m unittest test.test_collective_retry
PYTHONPATH=scripts python3.12 -B -m collective.retry_routes
LEAN_NUM_THREADS=1 lake --no-cache build PinwheelWitness.Retry
```

## Controlling the clocks as well as the state

The word has a particularly simple invariant for **any** k ≥ 3.
Write K=k+1. At any prefix of a permutation exactly one of
the K physical phases is absent. Initially it is k. A P rotates
it one step around K. R would identify phases 1 and k. Thus
on arrival at R the missing phase must be one of these two,
and on leaving R it must be k. At the end k must be missing
again. This gives precisely the concatenations of

| Flags | Length | Matches across all k starts |
| --- | ---: | ---: |
| R | 1 | k−1 |
| PPR | 3 | 3(k−1) |
| P to the power K | k+1 | k² |

In particular a run of passes before R has length 0 or 2
modulo K. A trailing run has length 0 modulo K.
[Returns.first](../../Pinwheel/Collective/RetryPanel.lean)
gives the decomposition. Each tile permutes the k phases.
For n flags let d be the number of full turns of P, counting
the integer quotient in each run separately. The
[total charge](../../Pinwheel/Collective/RetryPrice.lean)
is **(k−1)n+d**. Replacing R by P cannot decrease d. If the
bill h is the same on every start then kh=(k−1)n+d with
Kd ≤ n, so for some natural a,

```text
n = k a + (k+1)d
h = (k−1)a + k d.
```

These pairs are exactly the possibilities for the identity,
by concatenating whole rotations of R and whole turns of P.
[RetryRates](../../Pinwheel/Collective/RetryRates.lean) checks
both directions.

### A complete price test for two alternatives

Specify two maps f,g and two vectors x,y of **signed** match
charges, one entry per input. Allow a common offset b, also
chosen by the compiler. Require equal lengths and pointwise
ordered flag words, with f on the lower word. Then

* If both maps are permutations, the only restriction is
  **sum x ≤ sum y**. For example charging an extra match to
  just the first start on the lower word and nowhere else
  is impossible, regardless of the amount of padding.
* If either map merges even one pair, every assignment
  is possible. This includes the preceding example.

Here is how [the proof](../../Pinwheel/Collective/RetryLaw.lean)
turns a global test into local instructions. Compare K copies
of R to K copies of P. The first rotates by one and spends k
matches except at input k−1 where it spends k−1. The second
is the identity at cost k. Restore the rotation and permute
the labels with the earlier fixed-price construction. Now
one can [subtract one](../../Pinwheel/Collective/RetryDebit.lean)
on any one input of the lower word, or on any one input
of each word independently. Choose a large common price
and [subtract both lists of deficits](../../Pinwheel/Collective/RetryPrices.lean)
from it. The total inequality says exactly that the second
list runs out first or at the same time. Follow with the
desired fixed-price maps.

For a collision f(i)=f(j), first merge i into j on that
side. Thereafter a charge at i costs nothing on that side.
This can compensate *either* imbalance in totals. Use the
same argument for a collision in g. Composition adds the
price of the second instruction at the **image** of the
first. Moving a charge through a collision without accounting
for this change in multiplicity would give a false law.

Even a whole finite instruction library can have one length
and one base charge. The two columns (k,k−1) and (k+1,k)
have determinant one. Express each instruction's pair (n,b)
in this integral basis, take nonnegative coordinatewise maxima,
and pad each difference with the two identity operations.
[RetryAlphabet.uniform](../../Pinwheel/Collective/RetryAlphabet.lean)
proves the exact test for a common library. It gives existence,
with no promise of fitting a particular match counter or TX
buffer. The [union of many requests](collective-colors.md)
introduces restrictions that a pair cannot detect.
