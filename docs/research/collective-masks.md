# Programming around missing slots

In [the layout test](collective-catalan.md#the-layout-test-is-exact)
we may lose the right to program a position. Suppose the
participants know the mask **before** choosing their encodings.
They can leave those positions open. Can we promise the entire
library despite any R such losses?

At origin zero on k=2m−1 ≥ 3 levels, the shortest duration is

```text
k−1 + 2R − floor(R/m) dates.
```

No other origin improves this. For five levels, four dates
suffice with no reserve. Six dates can accommodate one missing
slot, eight can accommodate two and nine can accommodate three.
All use the same phase dynamics. Each date still costs m
symbols. The changing codebook depends only on the public mask.
An unknown fault that turns an approval into a veto during
execution is outside this result. Even one such error can break
the identity program.

[The analyzer](../../scripts/collective/cut_network.py)
constructs the new encoding.
[The budget calculator](../../scripts/collective/cut_margin.py)
returns either a reserve or a smallest obstruction. The proofs
below are mathematical arguments based on the Lean shift theorem.
The counts and budget formulas are separately tested.

## What does a reserve cost?

Set N=k(k−1)/2. In the comparator scan an actual exchange at
cut r changes the set of labels in the first r places, increasing
their sum. Other cuts leave this set unchanged. Every cut must
exchange at least once. Delete the **last exchange at r and
all subsequent uses of r**. The set in that prefix can no
longer reach the right value. Thus after its last exchange
each cut needs at least R further copies. Across all cuts we
need at least

```text
N + R(k−1) programmable positions.
```

This lower bound applies to arbitrary cut lists. To see why
it is sharp on the wheel, call a list alternating when its
restriction to every neighboring pair of cut numbers alternates.
A slot for cut r at date t is also a slot for r+1 on the
previous date, when that date exists. Inside a date r comes
first. With the permitted even phases, two successive dates
cannot both lack a given cut. These facts imply alternation,
including at the seam.

Take a successful alternating list that meets the last-exchange
condition. Retain the N actual exchanges as an ordered request
list. Map each request for occurrence j of its cut to occurrence
j+e of that cut, starting with e=0. If that occurrence is
missing, increase e by one and try again. Never decrease e.
Each failure is charged to a distinct lost position since
the indices for any given cut strictly increase. The R spare
copies are sufficient.

This assignment respects order at each cut and between adjacent
cuts. For two neighboring cuts, shifting both by the same number
of occurrences preserves their order by alternation. Shifting
the later one further cannot reverse it. Any other swaps of
request order are between disjoint comparisons and have no
effect. Thus one can run the original exchanges in their new
slots. This also works directly on the compiled vetoes, since
cuts with indices differing by at least two act on disjoint
pairs. Alternatively, recompile on the available positions.
The minimum spare count is therefore the exact reserve for
an alternating list.

### Convert to dates

The first k−1 dates at origin zero have exactly N available cuts
and already sort. In k more dates each cut receives m copies.
In any further two consecutive dates each cut receives at
least one. Write R=qm+u with 0 ≤ u < m. Append qk+2u dates.
We get at least R spares per cut and hence the claimed bound.
Trimming the tail after exactly R extra occurrences of each
cut attains the minimum programmable position count too.

For the converse take one fewer date. Over any k dates the
number of available cuts is m(k−1). In s < k dates it is at
most sm−floor(s/2), since the moving reference occupies a
waiting phase on at least floor(s/2) dates. If u=0 the
initial k−2 dates give fewer than N. If u>0 there are q+1
whole periods and 2u−2 dates. Their total is short by at
least m−u positions. Shorter prefixes cannot do better.

### An independent obstruction

Even without alternation, let E(d,r,z) be the fewest deletions
required to make the [prefix count](collective-catalan.md#why-shifts-force-sorting)
H(d,r) strictly less than z. Initially the cost is zero
if max(0,r−d) < z, infinite otherwise. On visiting r, update
just its column, using the previous costs.

```text
E'(d,r,z) = min(E(d,r−1,z−1), E(d,r+1,z), 1+E(d,r,z)).
```

The first two cases keep the comparator. Failure on either
side suffices. The last case removes it. No two failure
certificates have to be combined. At the end take the minimum
over 1 ≤ d < k at r=z=k−d. These counts suffice, because
packing all labels ≥d into the first k−d places for every d
forces the descending order. Keeping the minimizing choices
yields an actual obstruction.

## The polygon on a guard

For R=1 and k=5 the 14 positions at six dates correspond to
the 14 diagonals of a heptagon. Mark every unavailable
position. **All rules remain programmable exactly when the
marked diagonals do not cross.** A triangulation frees four
positions, leaving the minimum ten programmable. There are
42 such minimum placements and 197 feasible masks in total.

More generally take the shortest robust calendar above at
origin zero. For each cut retain the copies through its last
exchange in the first k−1 dates, then exactly R more. The
statement below is exact for this trimmed list. On the
untrimmed list it gives a sufficient test. Extra positions
can save a layout that fails the trimmed test.

Use a regular polygon with k+2R vertices numbered clockwise
from zero. For cut r at occurrence j, starting from zero,
use the diagonal connecting

```text
j + floor((r−1)/2),    j − R − 1 − floor(r/2)
```

modulo k+2R. A set of missing copies is feasible iff it
contains no R+1 **pairwise crossing** diagonals. Sharing an
endpoint is allowed.

Here is why the [type A correspondence of Ceballos, Labbé and Stump](https://arxiv.org/pdf/1108.1776#page=6)
applies. The first k−1 dates use each even cut m times and each
odd cut m−1 times. Every adjacent pair alternates starting at
the even member. Up to commuting non-neighbors, the word is
therefore m−1 repeats of c=(even cuts, odd cuts) and then
the even cuts. Indeed, orders within equal or adjacent cuts
determine the partial order, and any two extensions differ by
commuting non-neighbors. This prefix of the infinite repetition
of c is a reduced expression for reversal, so it is also the
first possible reduced subword, the c-sorting word. With the R
extra copies the trimmed list has the same adjacent orders as
R copies of c followed by that sorting word. The cited theorem
identifies deletions leaving a reduced word for reversal
with the sets avoiding an (R+1)-crossing. Its endpoint formula
specializes to the two indices above. A remaining reduced
subword suffices for our application since we can leave the
other cuts open. Conversely any successful comparator scan
contains its N exchanges as such a subword.

At width five with R=2, 13,777 of 262,144 masks on the trimmed
list work. Among triples of erasures exactly 84 obstruct it.
That is one obstruction per choice of six vertices of the
nonagon, whose opposite pairs are forced. At R=1 the analogous
number is 35 out of 91 pairs on the heptagon.

## If every phase could wait

Now allow every cut on every date. An ascending sweep over
cuts 1,…,k−1 is alternating, as is its repetition. Each full
sweep moves the smallest remaining label to the last remaining
place, and k−1 sweeps suffice. The largest label needs k−1
leftward moves, at most one per date. In the first R dates
one can disable the last cut to make each of those dates
useless for this label. Thus the shortest robust length in
this hypothetical alphabet is k−1+R. This assumes the extra
positions are independently programmable at the same cost
per date. The present guard does not supply that interface.

What is the probability of keeping the whole library? Let
positions be available independently with probability pᵢ
on date i. With n=k−1 dates, the answer is

```text
∏ᵢ pᵢ × ∏ᵢ<ⱼ (pᵢ+pⱼ−pᵢpⱼ).
```

For constant probability p this is pᴺ (2−p)ᴰ where
D=(k−1)(k−2)/2. Exactly 3ᴰ masks work. Of these 2ᴰ
use exactly N programmable positions. The product formula
does not pair up independent physical positions. For example,
in the four-level problem the cut at date 0, level 2 can
be disabled on its own, yet disabling it together with either
(date 1, level 3) or (date 2, level 2) prevents sorting.

### Derivation and extension to longer programs

Give each available position on date i a weight xᵢ, each
unavailable position weight 1. The sum Z over successful masks
is a stable Grothendieck polynomial of staircase shape
λ=(k−1,k−2,…,1), with positive coefficients. The following
derivation explains the use of an existing enumeration.

* Replace cut r by generator k−r. This reflects the diagram,
  fixing reversal and making every date a strictly decreasing
  word. Successful masks correspond bijectively to words that
  sort to reversal under the idempotent compare-exchange rule,
  with nondecreasing date indices and strict decrease in the
  generator index inside a date. See [Buch et al., equation (7)](https://arxiv.org/pdf/math/0601514#page=5).
  Evaluating their signed polynomial at −x and multiplying by
  (−1)ᴺ counts these masks positively.
* [Their Theorem 1](https://arxiv.org/pdf/math/0601514#page=2)
  leaves only the staircase shape. No label above k−1 can
  occur in a word for reversal on k letters, since an exchange
  beyond that support cannot be undone. A strictly increasing
  tableau on 1,…,k−1 fits inside the staircase, and reversal
  requires all N boxes. Entries in row i and column j must
  therefore be i+j−1 with one-based indices. Its column word
  reverses the labels.
* The [bialternant formula, Hwang et al. (1.3)](https://arxiv.org/pdf/2104.04251#page=3)
  with α=0 and every β=−1 gives the positive generating
  function below. Equivalently apply the preceding sign
  substitution to the signed polynomial with all β=1.

For n ≥ k−1 pad λ with zeros. Then

```text
Z = det[xᵢ^(λⱼ+n−j) (1+xᵢ)^(j−1)] / det[xᵢ^(n−j)].
```

If several weights coincide use successive Taylor coefficients
of the rows in **both** determinants. The ratio is polynomial.
[The exact counter](../../scripts/collective/cut_count.py)
uses integer arithmetic. This expression is symmetric even
for longer programs.

For n=k−1 we have λⱼ=n−j+1. Factor xᵢ(1+xᵢ)^(n−1) from
each row. The remaining determinant is a Vandermonde in
xᵢ²/(1+xᵢ). Cancel the ordinary Vandermonde to get

```text
Z = ∏ᵢ xᵢ × ∏ᵢ<ⱼ (xᵢ + xⱼ + xᵢ xⱼ).
```

Setting xᵢ=pᵢ/(1−pᵢ) and multiplying by ∏ᵢ (1−pᵢ)^(k−1)
gives the probability, with boundary cases by continuity.
In particular Z(x,…,x)=xᴺ(2+x)ᴰ gives all counts by size.

On the actual even checkpoints the shortest aligned program
uses **every** available cut. Its success probability is pᴺ
when all availability probabilities equal p. With different
probabilities the dates are generally distinguishable. For
k=5 and b=0 the four dates have 2,3,2,3 available cuts,
so interchanging the first two probabilities can matter.

## Reproduce

Run `PYTHONPATH=scripts python3.12 -B -m collective.cut_audit`
and `python3.12 -B -m unittest test.test_collective_cuts`.
[The audit](../../scripts/collective/cut_audit.py) compares
the placement polynomial against permutation counts through
k=8 and checks the integer determinant with different and
repeated weights. It compares the simple budget and the
minimum obstruction across 1,610 layouts up to k=15, tries
200 irregular layouts against exhaustive deletion, and
tests the polygon correspondence on every subset at k=3,5
for R=1,2 and smaller deletion families at k=7,9.
See [the journal](journal.md#placement-counts-and-losses-december-30).
These are exact finite checks with no gate or electrical claims.
