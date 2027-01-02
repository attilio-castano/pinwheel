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

## A coverage decision with a reversible fallback

There is an exponential difference between two tiny panels.
The task is precise. Preserve every starting alternative on
each proper subset of m requests. If all m are represented,
identify at least two alternatives. No further demand on the
image or the number of matches. All m ≥ 1. Both designs
below have a single spare physical phase.

### Three usable states require exactly 2^m flags

At k=3 look at the word when all requests are present.
Every R is fixed. Examine the runs of P terminated by these
fixed R flags. An even run and its terminator permute
the three states. A final unterminated run only rotates
the four physical phases, never losing information. Thus
a collision requires an odd run ending at R. In that very
window every proper subset must have an even number of P
flags, since every returning tile has even pass count.
The fixed R restores the panel on those rows so a
collision cannot be hidden by moving a distinction
temporarily into the spare.
[Loss](../../Pinwheel/Collective/ColorsLoss.lean) and
[Four](../../Pinwheel/Collective/ColorsFour.lean) justify
cutting out this window.

Here is why even overlapping masks cannot save a flag.
For any string whose pass parity singles out full coverage,
in either polarity, separate the flags into two lists.

* A turns on when the first request arrives by itself
  and is off with no requests.
* B is unaffected by that request. This includes constants.

Remove the first request from every mask. With that request
present the result still singles out full coverage of the
remaining m−1 requests, using B and a constant. Comparing
the answer with and without it, A does too, with a constant
equal to its own length modulo two. For m ≥ 2, the empty
set of remaining requests makes the difference zero. All A
masks are off there, so **A has even length**. Each list
needs at least 2^(m−1)−1 by induction. Round A up to 2^(m−1)
and add. The base case of one request needs one nonconstant
flag. Include the fixed terminating R for a total of 2^m.
[Parity](../../Pinwheel/Collective/ColorsParity.lean) and
[Exponential](../../Pinwheel/Collective/ColorsExponential.lean)
check the argument including the two polarities.

Use every nonempty mask once in reflected Gray order.
For three requests a, b, c the program is

```text
a   a∨b   b   b∨c   a∨b∨c   a∨c   c   R
```

At the next size, copy the old list without R. Then copy
it backwards adding the new request to each mask. Append
the new request alone and then R. If the new request
is missing, the old waveform runs forwards and backwards.
Every old gap survives. The central run is doubled. Even
if every old request is present this makes all runs even.
If the new request is present, it appends a full even
block of passes for sizes at least two. For a proper set
the old list already has even runs. Only the full set
produces the single odd run. The last R collides two
starts and leaves the results on the represented panel.
[grayOptimal](../../Pinwheel/Collective/ColorsGray.lean)
checks correctness, width and optimality for all m.
A flag takes three raw ticks on this panel.

### Four or more usable states suffice in linear length

Use k ≥ 4. Begin with two passes. Send one block of K
flags per request. A present request produces all passes.
A missing request produces all misses. End with PPR.
This is exactly **(k+1)m+5** flags.

Up to the first missing request the complete pass blocks
are whole turns. That request's first R therefore safely
closes the leading PP. The remaining misses, every later
block and the final PPR all permute the represented
states. With everyone present the word acts just like
four passes followed by R. Starts k−4 and k−2 reach k
and 1 before R and collide at 2. This is precisely where
k=3 fails. For k=3 four passes already make a whole
turn. [linear](../../Pinwheel/Collective/ColorsLinear.lean)
checks both cases of coverage for every k ≥ 4.

| Requests | 3 starts, 4 physical | 4 starts, 5 physical |
| ---: | ---: | ---: |
| 4 | 16 flags, 48 ticks | 25 flags, 100 ticks |
| 8 | 256 flags, 768 ticks | 45 flags, 180 ticks |
| 12 | 4,096 flags, 12,288 ticks | 65 flags, 260 ticks |
| 24 | 16,777,216 flags, 50,331,648 ticks | 125 flags, 500 ticks |

The left column is optimal. The right is one construction.
Every request needs at least one flag distinguishing the
full set from that set minus just this request. One flag
cannot do that for two requests. Their two smaller sets
have union the full set. At least one fixed R is needed
as well. Thus the right column has the right order of
growth for fixed k. This separation concerns a task
with a reversible fallback on the whole panel. A receiver
that can discard the initial state can simply scan m bits.
Neither construction guarantees a common bill on all rows.

### Holding the logical panel fixed

For the next comparison promise only three distinct
inputs. Try keeping the fourth usable phase as a memory
of a missing request. Require literally the identity on
every failure and a specified collapse on success, with
a fixed match bill on every row and input. Compare four
versus five **physical** phases. Check if conditional
adjacent merges supply a short program. Try to remove
the repeated rotations by changing which phases represent
the logical inputs. Check exact widths, per-input charges,
all small assignments and boundary cases with the same
local limits, up to two million records per partition.
Seek the best constant number of flags per request for
a repeatable cell as well as the asymptotic separation.

### Fixed-price candidate before search

With k=4 try PPPP followed by the request flag. The
leading passes take initial q to q−1 modulo 5. For a
pass the last step restores q. For R expect exactly
0→2 and everything else fixed, spending four matches
on every input either way. Hold 2 as a fallback.
Require logical starts and ends 0,1,2 with identity
on a miss and 0→1 otherwise. Search the shortest
constant entrance and exit around any number of these
cells, testing the total price on all six logical paths.
Allow intermediate phases anywhere. Compare with
independent relabeling by fixed-price permutations.
Check through 12 flags separately at each end and
test whether a repeatable cell on four usable phases
returning the same labels for all-present can improve
on five. No new physical simulation.

## Same three logical inputs, constant bill

One extra physical phase gives a stronger separation.
Take 0,1,2 as both input and output labels. On full
coverage send 0 to 1. Otherwise leave everything
unchanged. Also leave 1 and 2 unchanged on success.

* Four physical phases need at least 2^m flags, even
  allowing arbitrary proper-subset permutations and
  different prices. This is the previous lower bound.
* Five physical phases suffice in **5m+15 flags**, each
  four ticks. Every path spends exactly **4m+11**.
  For m=12 the raw clocks are at least 12,288 versus
  exactly 300 in this program. The second program spends
  59 matches. The two examples have the same initial
  labels and query interface. There is no claim of
  optimal length for the second program.

Here are all the flags, from left to right. Each ? is
a single request. A participant who can cover request
i supplies a passing sample at that position.

```text
0100    1111?   1111?   ...   1111?    00010110000
```

| Input | After setup | After every test passes | After any test fails |
| ---: | ---: | ---: | ---: |
| 0 | 0 | 0 | 2 |
| 1 | 1 | 1 | 1 |
| 2 | 3 | 3 | 3 |

Setup costs three matches. The final eleven flags send
0,1,2,3 to 1,1,0,2 with eight matches. Phase 2 in the
middle records a failed attempt to commit the change.
It is an extra represented state, distinct from the
spare physical phase 4. There is no separate flag
register. The middle word also tests **any conjunction
of OR clauses** by replacing each ? with a mask.
Multiple requests per participant and repeated items
are allowed. This is a useful conditional substitution,
not yet a general evaluator for formulas of every shape.

Why so short? On k+1 physical phases, k passing flags
move q to q−1 modulo k+1. For q=0 the last step
from k either restores 0 or sends it to 2, both
free. For every other represented q the last step
from q−1 simply restores q, at cost one. All starts
pay exactly k. The substitution is idempotent.
[Reserve](../../Pinwheel/Collective/ColorsReserve.lean)
proves that for every k ≥ 3.
[Latch](../../Pinwheel/Collective/ColorsLatch.lean)
checks the individual control words at k=4 and
the exact contract for any number of tests.

Timing here excludes wiring, startup, reading out the
logical label and the sender's work to generate its
flags. A 300-clock word needs 75 program flags, 12 of
them variable. With a template the sender needs only
its local request bits. Per-frame testing by a real
receiver would require the **changed transition**,
suitable launch and enough credits. A simple external
receiver can compute ordinary coverage in 12 slots
with a Boolean register. The gain is over preserving
state in this particular clocked primitive.

## Does a larger gap buy a third color?

The [five-state result](collective-five.md#exactly-two-masks)
for the unchanged guards excludes any two of three roles
at *every* positive gap. Revisit this question on the
proposed retry transition. Keep the same request language,
arbitrary comparisons of the total over a complete
permutation and no cost limit on the width. For k usable
starts write K=k+1. Test the following prediction for any
positive integer gap d.

| K modulo 3 | Smallest d for three colors | Predicted other possible gaps |
| ---: | ---: | --- |
| 0 | 1 | Every d ≥ 1 |
| 2 | 2 | Every d ≥ 2 |
| 1 | 3 | Every d ≥ 3 |

Expect at most three colors. With three, an item that
belongs to two maximal failures must belong to the third.
Thus the three colors have disjoint membership. Items
meeting none of the failures suffice by themselves.
Test this for arbitrary word lengths. Do not assume
independent masks or identical input widths on each row.

1. Remove any K consecutive passes even at the empty
   set. Each is then a pass on all rows. Deletion must
   preserve every final phase and subtract one turn.
   Split at the misses fixed by the full set, adding
   a closing R if needed. Can every profile of spread
   D be achieved with at most (K+3)D flags up to an
   additive constant in price, ignoring the desired
   permutation?
2. In a positive block with two prices and gap t, expect
   width Kt or Kt+2, empty price zero in turns and every
   high row paying t. On an unsuccessful row all passes
   should occur in isolated adjacent pairs. The union
   of two distinct maximal failures must be successful.
   An isolated pair would then waste at least three
   positions including a separator. Compare the position
   of the first pair in each failure.
3. For three colors, try gaps one and two with three
   low words whose pairwise unions each achieve the
   target. Compare the missing positions in the three
   unions. Try periodic pair starts ABCABC… and one
   missing start at a boundary between groups of whole
   turns. Check actual permutations and totals too.
   For larger gaps try concatenating constructions.
4. For any baseline with a new increase or collision,
   test whether some one or two additional items always
   witness one. If three proper subwords all have no
   new turn and between any two already cover all the
   flags, look at the very first pair of passes. Derive
   a lower bound on the price variation among proper
   sets in a selective merge.

Check small domains by enumerating isolated-pair words
independently of the proposed formulas. For gap one use
K through 12. For gap two try K through 8 with a separate
bound on the search. For the constructions test all
k through 128 with small positive gaps, accounting for
raw ticks. Use the same local limits, no netlist or
hardware claims. Keep source and negative controls.

## A finite test for every reversible price profile

For each supply set X let a(X) be the sum of the integer
prices prescribed across the k usable states. Put

```text
D = a(full) − a(empty)
K = k + 1
```

If the final state maps are permutations and k ≥ 3, the
table is programmable exactly when a word of length at
most **(K+3)D** flags permutes the panel on every row and
makes **a(X) − a(empty)** complete turns on row X. Negative
D is impossible. A turn is K consecutive passes, counted
disjointly within each run. The bound applies to a witness
of the price profile. The program implementing the chosen
permutations and individual transfers may be longer.

[decidePrices](../../Pinwheel/Collective/ColorsFinite.lean)
proves the criterion. The alphabet is finite, with a
constant pass and the OR of any subset of items,
including none. For n items even a single column has
2ⁿ+1 possibilities. This establishes decidability, with
no claim of practical exhaustive search at large D or n.

1. [Trim](../../Pinwheel/Collective/ColorsTrim.lean)
   deletes a complete turn present on the empty offer.
   It is present on all offers. At any possible phase,
   including the spare one, it acts as identity. Removing
   it subtracts exactly one turn, even from a longer run.
   Repeat until the empty row costs zero in turns.
2. Append a miss. Every row still permutes and no turn
   has been added. [Split](../../Pinwheel/Collective/ColorsBlocks.lean)
   at every flag that misses on the full set. This
   separates a sequence of returning blocks with additive
   prices. A block with no turn on full supply contributes
   nothing on any row. Discard it.
3. A remaining block contributes t ≥ 1 turns at full
   supply. Its pass run must have
   [width](../../Pinwheel/Collective/ColorsWidth.lean)
   Kt or Kt+2. Including the closing miss that costs
   at most (K+3)t flags. The t values sum to D.
   [Compact](../../Pinwheel/Collective/ColorsCompact.lean)
   establishes the bound on the combined word.
4. Restore the requested maps and charges by the earlier
   [row construction](../../Pinwheel/Collective/ColorsLaw.lean).
   Its cost is outside the bound. In particular D=0
   needs no price word at all, though the final state
   table can be complicated.

## A local test for the first change

Start from **any** fixed supply X. Suppose that on X
the k starts are permuted. Add a set Y. If this
breaks the permutation or changes the sum of prices,
some subset of **at most two** items from Y already
does so. A collision is one way to break the
permutation. Finishing in the spare position is
another. The small witness need not distinguish
these two failures. The statement concerns which
inputs need to be tested, independent of word length.

[The proof](../../Pinwheel/Collective/ColorsWitness.lean)
uses the following closure rule. Fix X and remove its
complete turns. A zero-turn returning word comprises
misses and isolated pairs of passes followed by a miss.
Consider [three offers](../../Pinwheel/Collective/ColorsThree.lean)
with the same union taken two at a time. If each returns
at zero turns, the union does too.

* A leading miss of the union is a miss of all three
  offers. Strip it off.
* A leading pass of the union occurs on at least two
  of the offers. Both start with PPR. Those two already
  cover the union, so it also starts with PPR. The
  third offer misses at that R too. Cut after it.

The price on each remaining word stays zero. Repeat.
If a minimal change needed three or more new items,
omit each of three different items in turn. Those
three smaller supplies contradict this closure rule.

### How much does a selective merge reveal?

A merge exactly on full coverage with m ≥ 1 requests
and **all k starts preserved on every proper supply**
must have at least **⌊(m−1)/2⌋** variation in its sum
of matches on proper supplies alone. At any proper
supply with at least three missing items, a change
can be forced with at most two more items. We are
still short of full coverage so the new supply must
permute, forcing a strict price increase. Start at
empty and repeat. [spread](../../Pinwheel/Collective/ColorsSpread.lean)
proves this argument with actual total match counts.

For m ≥ 3, a constant bill on all the proper supplies
is therefore impossible. This explains why
[reserving a usable phase](#same-three-logical-inputs-constant-bill)
makes a qualitative difference. The lower bound
does not apply when the contract covers only three
of the four usable inputs. The sum over hypothetical
starts does not imply a leak of that size on a
particular execution.

## Why there are only three roles

Say F is true exactly on the offers that pay the higher
price. Assume both prices occur, and every row permutes
the k usable states. A *maximal loss* is a largest-by-inclusion
offer still paying the lower price. Distinct maximal
losses must win in combination. The following restrictions
hold even for very long programs.

1. Remove the turns common to all and split as in the
   [finite test](#a-finite-test-for-every-reversible-price-profile).
   In a block with t > 0 turns on full supply, every loss
   must pay zero and **every win must pay t**. Indeed
   each block is nonnegative and bounded by its own
   maximum. [Levels](../../Pinwheel/Collective/ColorsLevels.lean)
   extracts one such block with t ≤ d.
2. A loss has only isolated pairs of passes. A win
   has a block of Kt or Kt+2 passes, or Kt passes and
   exactly two misses. Each miss splits runs only at
   [whole turns](../../Pinwheel/Collective/ColorsDense.lean).
   A [new run](../../Pinwheel/Collective/ColorsPulse.lean)
   on a win must include the position two places later.
3. If there are multiple maximal losses, none of them
   can be silent. Their first [pairs](../../Pinwheel/Collective/ColorsRise.lean)
   must [start](../../Pinwheel/Collective/ColorsStarts.lean)
   one or two places apart. Equal starts or a longer
   separation would leave an isolated pair on their
   union. The starting positions modulo three give
   distinct labels. Four maximal losses are impossible.
4. Anything common to two maximal losses must be
   silent. Even one pair would force the same pair
   on both, again isolated in the union. A silent
   contribution can be added to **any** loss.
   Thus an item belongs to zero, one or all three
   [maximal losses](../../Pinwheel/Collective/ColorsMaxima.lean).
   The first type wins by itself. The second has
   one color. The third is irrelevant.

[Roles](../../Pinwheel/Collective/ColorsRoles.lean) turns
this into an explicit Boolean rule. A triangle of three
losing offers whose pairs all win requires three colors.
Without a triangle, two OR masks suffice. With one, take
the complements of the three pairwise unions of maximal
losses as the masks. Win on hitting at least two masks.

## Why three colors sometimes cost more

[triangleCost](../../Pinwheel/Collective/ColorsGap.lean)
proves the lower bounds in the [prediction](#does-a-larger-gap-buy-a-third-color).
Restrict the original program to the [union](../../Pinwheel/Collective/ColorsProjection.lean)
of a triangle's offers before extracting the block. This
ensures that every flag in the block is active on at least
one of the three offers, even if other requests could
have won on their own. Number positions from 1.

* Call the [first](../../Pinwheel/Collective/ColorsFirst.lean)
  active offer A. No other offer can start with it.
  BC must be on at 2. Otherwise AB and AC must pass at
  3 where A is off, forcing B and C to start together.
  BC misses at 1, so the block has length Kt+2 and BC's
  only other [hole](../../Pinwheel/Collective/ColorsHoles.lean)
  is at Kb+2 for 1 ≤ b ≤ t. AB and AC cannot miss
  during the first K positions.
* In any interval covered by all three pairs, every
  three consecutive positions require six passes
  across A, B and C. Each offers at most two, forcing
  the [periodic pattern](../../Pinwheel/Collective/ColorsRhythm.lean).
  A starts with PPR. Whenever positions 2 through H
  are covered by all pairs, each position 1 modulo
  three up to H starts another A pair. If H+2 is the
  very end and A must cover that end, H must be a
  multiple of three.
* For t=1, take H=K. BC misses the end, so A covers it.
  For t=2, suppose K is 1 modulo three. A must rise
  at K, pass at K+1 and miss at K+2. BC cannot also
  miss at K+2. Its second miss must be at 2K+2,
  covered by A. Now AB and AC cover 1, K+1 and 2K+2.
  Neither can have two legal holes. Both cover the
  entire block. Take H=2K to get a contradiction.
  [Breaks](../../Pinwheel/Collective/ColorsBreaks.lean)
  checks the two cases on the same block.

The impossibility is a statement about a particular
charge and state-preservation contract. Two-of-three
as a Boolean computation remains easy for a receiver
that simply samples three role bits and decodes them.

## A construction at every allowed gap

[The binary classification](../../Pinwheel/Collective/ColorsBinary.lean)
is an equivalence. Assume F(empty) is false and F(full)
is true. The aggregate charge can be a constant plus d
on F and the constant elsewhere exactly when either

* F requires both of two OR masks, or
* F requires at least two of three OR masks and d meets
  the [threshold](#does-a-larger-gap-buy-a-third-color).

Here k ≥ 3 and d ≥ 1. The threshold is 1, 2, 3 when K
is respectively 0, 2, 1 modulo three. Take d as large
as desired above the threshold. This statement is for
the proposed transition in the framed model. It concerns
the same programmable totals as [the table law](../../Pinwheel/Collective/ColorsLaw.lean),
with arbitrary rearrangements allowed after choosing a
price witness.

Use [segments](../../Pinwheel/Collective/ColorsSegment.lean)
with m pair starts, giving m+1 flags. At each position
from 1 to m begin a **two-flag** pulse controlled by a
mask. [Combine](../../Pinwheel/Collective/ColorsPaint.lean)
by OR, cycling through A, B, C. Use A, C, B instead
if m is divisible by three. The first mask is always
A. The last is A if m is 1 modulo three and B otherwise.
For at least two active masks, every internal position
passes. The endpoints are precisely the two boundary
mask values. On a loss there are only isolated pairs.
At a junction we must [account](../../Pinwheel/Collective/ColorsSpacing.lean)
for the last pass if the segment ends in a pair.

1. For two masks take m=Kd−1 and C permanently off.
   On success the segment is Kd passes.
2. For three, if Kd is divisible by three take m=Kd+1.
   On success we can get Kd+2 passes or Kd passes
   between two misses. [Singles](../../Pinwheel/Collective/ColorsSingles.lean)
   verifies both one-segment programs.
3. Otherwise split d into positive parts p and q so
   Kp is 2 modulo three. Use p=1 for K equal to 2
   modulo three and p=2 for K equal to 1 modulo three.
   The price floor ensures q is positive. Then Kq
   is 0 or 2 modulo three. [Join two segments](../../Pinwheel/Collective/ColorsDoubles.lean)
   with Kp and Kq starts. Both start with A and end
   with B. No losing row can pay for both sides of
   the joint. Winning rows with AB have Kd+2 passes.
   AC and BC give whole runs Kp and Kq separated by
   one miss with one other miss at an end.

Add one [closing miss](../../Pinwheel/Collective/ColorsCharge.lean).
These price witnesses cost **Kd+1** flags with two
masks and **Kd+3** with three. Multiply by k for
raw ticks. They preserve the panel. Their particular
permutations and division of the bill between phases
are outputs of the construction.

### Are these witnesses shortest?

Compare all reversible programs in exactly this model,
including constant flags and arbitrarily many changes
of mask. Keep the output permutations and distribution
of prices unconstrained. Do not require a final miss
by definition. Ask for the shortest program with one
of three kinds of charge decision.

* A single OR mask should take Kd flags.
* Two necessary masks should require a closing miss,
  giving Kd+1 flags.
* Three necessary masks should require Kd+3. Within
  a contributing block the two extra positions are
  needed for the first absent pair. Can the block
  be the last thing in the word and save the miss?

Seek proofs for arbitrary gaps. Check the small examples
using the isolated-pair search above. Keep the physical
limits and workflows unchanged.

## Exact lengths

For every achievable Boolean decision with both prices
present, [leastWidth](../../Pinwheel/Collective/ColorsMinimum.lean)
gives the minimum length. The alternative word can have
any base cost, any legal output permutations and any
division of the charges among starting phases.
[The table compiler](collective-colors.md#a-finite-test-for-every-reversible-price-profile)
can impose other conditions at further cost.

| Class | Minimum flags | Example at k=5 and d=1 | Raw ticks there |
|---|---:|---:|---:|
| One OR mask | Kd | Any one provider | 30 |
| Two masks necessary and sufficient | Kd+1 | Both a pilot and a medic | 35 |
| Three roles necessary | Kd+3 | Any two of pilot, medic, guide | 45 |

The counts apply to a nonconstant decision at a positive
achievable gap. An item can supply multiple roles. No
final miss is assumed. The proof first trims the common
turns. Return to an actual bill with `relativeIff`.

* A win requires at least Kd positions for the d turns.
  At equality every position passes on every win. Every
  loss must end with a miss, since all its returning
  steps are single misses or PPR. Thus the final flag
  computes the whole decision, restricting it to an
  OR mask. Repeating that mask Kd times suffices.
* At most two extra positions leave no room for PPR
  on a win. Every pass belongs to a whole turn, even
  in the absence of a closing miss. Thus **every win
  has exactly Kd passes** by [Saturation](../../Pinwheel/Collective/ColorsSaturation.lean).
  Since any winning trace is contained in the full trace,
  it must coincide with that trace.
* Suppose three losses win in pairs. The two losses in
  each pair must have different first pass times. Otherwise
  their union would start with an isolated pair. But
  all three pairwise minima have to equal the same time
  on the full trace. This is impossible for three distinct
  times. [Ties](../../Pinwheel/Collective/ColorsTies.lean)
  gives the lower bound. The segment programs above
  attain both longer lengths.

These comparisons concern what the interaction can compute
**while leaving the k starting alternatives distinct**.
They do not count the price of preparing, measuring
or recovering a particular state. For example the raw
45-tick program for three roles increases the *sum*
of the five possible bills by one. No one-run decision
follows from that sum alone.
