# Scheduling a phase computation

In [one block](collective-blocks.md#the-exact-test),
make the last tick compulsory. The bill is exactly one.
On the residue chain 0,…,m a guard of stride m+1
rounds its current phase up to the next supported tick.
Such a map is extensive, nondecreasing and idempotent.
Conversely any map with those properties should work
by keeping its fixed points. Omitting just one tick
i < m sends i to i+1 without moving anything else.

This suggests a different problem from [compiling a
joint minimum of private maps](collective-catalan.md).
Now prescribe **one** nondecreasing extensive map f,
which may cease to be idempotent. Recover a schedule
for its actual computation. Ask about three prices.

* Depth is the number of full blocks, also the logical
  number of hits in the slow guard.
* Work is the total number of missing ticks. A faster
  observer can measure it by subtracting the hit count
  from the number of candidate ticks. For literal TX
  use four clocks per position as in the block proof.
* Load is work in a single block. Consider arbitrary
  per-block caps. These prices concern positions in
  a mask. Actual TX sends every position, including
  compulsory ones. Work does not measure electrical
  power or host service.

## Predictions before testing

Let the distinct outputs in increasing order be v_i,
the first inputs mapping to them a_i, numbered from zero.
Draw one half-open interval per output

    [a_i − i, v_i − i).

There are three predictions.

1. The least work is the **total length**. The least
   depth is the **maximum overlap**. The two minima
   can be attained together.
2. At any allowed depth T, optimally economical programs
   should be indexed by semistandard tableaux of a skew
   shape, with the number of copies of symbol t equal to
   the load in block t. Thus there may be a very large
   choice of equally good programs realizing the same
   state update. Look for a hardware consequence of the
   symmetry of their generating function.
3. Under a positive integer load bound B, predict

       T_min = max(maximum overlap, ceil(total length / B)).

   More generally write h_c for the number of intervals
   covering integer c. If the T allowed loads are b_t,
   expect feasibility exactly when for each j=0,…,T

       sum of the j smallest b_t ≥ Σ_c max(h_c − (T−j), 0).

   Seek a direct constructive test. Investigate whether
   allowing **more than minimum work** could help.

### Proposed mechanism

Follow only the representatives a_i through the blocks,
writing r_i(t) for their positions after t steps.
They can never merge, so

    r_i(t) ≤ r_i(t+1) < r_{i+1}(t).

Each step removes at least the ticks [r_i(t),r_i(t+1)).
Try removing exactly those. Check that all other inputs
in a fiber eventually catch up without overshoot.
Subtract i from each row to convert strict separation
to weak interlacing. Fill each interval with the time of
each advance. Read from largest i down to zero. Row
entries should be weakly increasing, columns strictly
increasing. This would give both the lower bounds and
a bijection for all minimum-work programs.

To balance loads, first ignore row order. Assign distinct
times within every column, sort the columns from top to
bottom, then sort each row from left to right. Try proving
that this maintains strict order in the shared columns,
using the stagger between adjacent rows. A cyclic assignment
before sorting would give loads differing by at most one.
Nonuniform capacities suggest a bipartite matching test.

### Context and validation

Related work includes [Higgins on minimum idempotent
factorizations](https://doi.org/10.1017/S0308210500022502)
for order-preserving transformations, and [Billey,
Jockusch and Stanley](https://sites.math.washington.edu/~billey/papers/bjs.pdf#page=22)
on skew Schur functions for 321-avoiding permutations.
These are antecedents for the algebraic questions.
Check the claim for these **specific guards**, including
the number and placement of holes in a block. No
priority claim.

Seek a proof and a small compiler. Test every target
against every short factorization through a stated
chain size, including nonminimal schedules. Check a
separate count by determinant when justified, a case
with many choices, worst-case delay and failure on
too small a load bound. Include the cost of resolving
private masks, counter credits and the representable
chain sizes in any proposed application. Use the
[usual limits](collective-protocols.md#initial-allocation).
Allow up to 20 minutes of single-thread host enumeration,
at most 1.95 million live states per partition, 50 million
raw ticks for recurrence checks, no new public experiments
without a separate decision. Keep attempts and any
discrepancies locally.
