# What can change the total by one?

[The union question](collective-union.md) remains even
after one can [choose any two programs](collective-retry.md).
For this study use the proposed rule only. No actual chip
has been changed. Let k ≥ 3 be the number of usable starts
and K=k+1 the number of physical phases. Every program
flag is a constant or the OR of a fixed subset of request
bits. Any set of requests is legal. Require a permutation
on the k starts for **every** request set. Count the total
number of matches across the k possible starts. This is
a price of the program, not a count measured in one run.

## Test before searching

Suppose the total rises by one between no requests and
all requests. Which Boolean functions of the set can be
the increment? Test this conjecture.

* Mark any requests that suffice by themselves. Among
  the remaining ones some have no effect. Give the
  others colors. The price rises on a marked request
  or on seeing at least **two different colors**.
* At most two colors are possible, except when K is a
  multiple of three, when exactly three should also be
  possible. Test K=4, 5 and 6 in particular. Seek
  uniform words meeting this bound at all larger K.
* More generally, at any price, a first increase over
  any baseline can always be witnessed by one or two
  newly added requests. Can we describe *all* reversible
  prices by an exact synthesis bound depending only
  on K and the range of totals? What happens when a
  merge is permitted?
* Distinguish implementing the price from implementing
  the final desired permutations with that price and
  assigning the charge to particular starts. Test
  independently varying the two by later composition.

Use the reversible language of the frame rule. Remove
the constant full turns of passes already present in
the bottom word. Split the rest at the fixed zeros of
the top word. If the range is one, only one block can
matter. Try reducing that block to K or K+2 positions.
A zero-price choice there should consist entirely of
pairs of passes separated by at least one zero. An
increase should require overlapping or adjoining
different pairs. In a three-color example try the
three translations of 110 with truncated ends.

Prove the structural and quantitative claims, using Lean
where practicable. Independently enumerate short valid
words, pairs and triples and check constructions from
the raw ticks. Use the [study budget](collective-union.md#conjectures-to-challenge)
with one study at a time, one thread for developing
proofs and at most two million live records per search
partition. Initially test short spaces through K=12
and larger specific constructions through k=128. Record
failed boundaries and exact commands. No RTL, layout,
or timing changes. Compare the result to simply asking
which colors are present on a passive wire.

### A selective merge

Try k ≥ 4 and a program of m blocks of K flags each.
Pass all K flags of block i if request i is present,
otherwise use R throughout that block. Prepend and
append two passes, then a final R. Does this merge
exactly on the full set? Can its price variation on
proper subsets be reduced? Check the exceptional k=3
and try deactivating the entire test whenever an
unwanted request appears. Seek lower bounds for
a merge that is invisible on every proper subset,
including uniform price and arbitrary mask programs.

For changing the state independently of the price,
a down-set of the form X ⊆ S can be asked by a
single mask on the complement of S. Try correcting
a table in decreasing order of cardinality, applying
one conditional permutation and one zero-total vector
per entry. Count the number of masks and the width
of the resulting program.

### A possible complexity jump at one extra phase

At k=3 every pass run before R must have even length
to preserve the three distinct states. Consider a top
word with its first collision at R. The corresponding
maximal run has odd length. Each proper subset must
have even pass count inside that same fixed window.
Try expanding its parity in the OR functions of
nonempty masks. Are **all** 2^m−1 terms necessary?
Try sending exactly those masks in binary reflected
Gray order beginning just after the empty mask.
Check the neighbors of every gap and the final R.
Compare k=4, with exactly one spare in both cases,
and prove or disprove that this is an exponential
versus linear separation even with arbitrary masks.

Independently check by counting and direct replay
through m=12. Keep only one assignment or one layer
at a time for larger spaces. For the proof use a
subcube of omitted items to identify the parity of
one individual mask. Verify that no price constraint
has entered this comparison. Test a uniform-price
requirement separately and compare with a direct
serial scan outside this reversible model.

## What the senders can choose independently

Yes, the permutation and the distribution of the bill
can be separated from its total. Let F(X) be any desired
permutation for the union X of n request bits. Let p(X,q)
be a signed charge for each input phase q, with one freely
chosen common offset for the whole table. The exact
[condition in Lean](../../Pinwheel/Collective/ColorsLaw.lean)
is the existence of a reversible flag program with full
turn count d(X) and an integer c satisfying

```text
sum over q of p(X,q) = c + d(X)     for every X.
```

The witness can have completely different permutations
and individual charges from the desired ones. Necessity
follows from the [one-word law](collective-retry.md#controlling-the-clocks-as-well-as-the-state).
Here is how to use it in the opposite direction.

1. [List every subset](../../Pinwheel/Collective/ColorsRows.lean)
   so no strict subset follows its superset. The test
   "did anybody supply something outside S?" is low in
   pass polarity on row S and high on all later rows.
   Every sender can do the test locally, including when
   several senders claim the same request. The two
   candidate words must be ordered. The [flag program](../../Pinwheel/Collective/ColorsWire.lean)
   proves the emitted flags commute with union.
2. Fix the **price** difference from the witness. Its
   sum is the same integer on each row. First assign
   any one vector of that sum unconditionally. Then
   work from the last row toward the first. Append an
   identity instruction adding the remaining difference
   at row S on the lower word and zero on the upper.
   Both additions sum to zero so the [two-choice law](collective-retry.md#a-complete-price-test-for-two-alternatives)
   grants the instruction. No earlier correction is
   disturbed. Put [this whole program](../../Pinwheel/Collective/ColorsAdjust.lean)
   *before* the witness so its charges refer to inputs.
3. Fix the **permutation** after the witness. Use the
   same row order, but track a common, still unexecuted
   relabeling Z of all solved rows. On a new row with
   current image C and target G, make the new common
   relabeling A = G ∘ C⁻¹. Ask the test for that row.
   Do nothing on the lower word. On every higher row
   apply A⁻¹ ∘ Z. The new common relabeling A will
   then restore those rows too. Start with the last
   row and use its target as Z. Only after reaching
   the first row do we execute the one outstanding
   relabeling unconditionally.

For arbitrary permutations alone, [route](../../Pinwheel/Collective/ColorsRoute.lean)
uses exactly 2^n blocks, one per row including the last
relabeling. Put L=2(k−1)k. Each block has 2kL flags
of k ticks and (2k−2)L matches per input, fixed for
every set. This is an upper bound for a general table.
The price construction adds a separate variable-width
library. Even n=10, k=5 already gives 409,600 flags
before assigning any nonuniform prices. A direct
serial union of 10 bits followed by a local table
needs far fewer slots. The point of the construction
is to isolate the invariant and to make structured
special cases worth seeking. It cannot be used as
a finite-buffer example without a different budget.
