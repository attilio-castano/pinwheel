# Which question costs the most on a passive bus?

Question opened at `6b9d1ea9`. Hold fixed the
[private offers](collective-options.md#offers) and the
[coordinate model](collective-dimension.md). Let the public
answer be **any function of which windows fail**. This includes
the entire report, the first or last choice, and single-bit
quota tests. Can there be an exact compiler for this whole
family? How far is a bus that canonicalizes its own results
from a bus that lets its listeners interpret them?

## Tests to try

Write N for the number of windows, k ≥ 2 for the number of
requirements per window, m ≥ 1 for the options per requirement,
R = (1+2^m)^k. A row is live if any demand survives. For a
set T of live rows consider the question restricted to failure
sets contained in T. Keep the full row at i if that question
depends on i. Discard the others. Try to prove exactly these
identifications are allowed by arbitrary further pooling.

For each i find all inclusion-minimal sets on which i matters.
Call their union as families H, and label each member Q of H
with its set D of such indices. Try one path through Q and one
optional approval on a labelled row as the only necessary
thresholds. Predict the two canonical costs

* sum of (1+m|D|) k^|Q| for binary coordinates,
* sum of m|D| k^|Q| with three or more levels.

For arbitrary decoding, try to recover the [existence bound](collective-dimension.md#exact-widths)
whenever the function depends on all N inputs.

**Extremal test.** The per-row families are antichains.
This suggests that asking for at least r failures is *hardest*
for timed coordinates at the best single rank r. The extra
binary term counts all distinct supports, which can be nested.
Try a stronger inequality by restricting to one fewer row if
the full set is absent, or to its unlabelled rows if present.
For sets of size s ≥ 2 charge (1+m|D|)/(1+ms) divided by the
layer size. Try a discount of 2/(N+1) on singleton contributions.
Check both costs against all small questions, including
nonmonotone ones. Compare with a worst-case serial exchange for
the threshold query, recording exactly who learns what.

Use the same [resource limits](collective-skew.md#construction-to-try).
One search at a time, no more than two million live cases
per partition, fresh attempts below `build/collective/`, one
Lean development thread. Leave hardware and entry untouched.
Keep algebraic widths separate from experimentally measured
clocks. Put pin experiments in the [order statistics study](collective-order-statistics.md).
