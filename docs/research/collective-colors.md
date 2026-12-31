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
