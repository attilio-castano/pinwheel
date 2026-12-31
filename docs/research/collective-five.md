# Five states under a union of requests

Return to the unchanged [crossed guards](collective-feedback.md)
at `60beee42`. The [paired-choice law](collective-choice.md)
permits any two transitions on the full five, with exactly
one inequality on two vectors of signed E charges if both
maps preserve all five. In the present convention the
requests combine by union, a request pulls the pin down
and the total E price must be nondecreasing with supply.
Keep the C and E guard profiles, four-tick symbols, shared
start and five panel states fixed.

## Experiment

1. Require a permutation for every request set. Can we
   ask to spend one more E match in aggregate **only**
   when every member of a list of masks is met? A
   particularly economical program would use one block
   per test with a setup and a close. Look for two
   unordered five-state panels A and B, A before any
   failure and B after the first failure. A low word
   should preserve each panel. A higher word should
   move either to B. The charges can differ on the
   first failure, with a correction when closing.
   Try an exact search over the reachable
   [price labels](collective-choice.md#why-one-inequality-survives)
   and over actual panels. Look for a shorter derivative
   using unconditional masks that test several requests.
   If impossible, identify the smallest obstruction.
2. Can every nondecreasing total price be compiled?
   The superlevel sets of such a price are monotone
   Boolean functions. A finite monotone function can
   be given by a conjunction of OR clauses. A construction
   for one extra match on success would therefore
   suffice. Distinguish the existence of the words
   from their length. A truth table can be exponential.
   Test the unit charge on two or three independent
   requests first. Consider restrictions imposed by
   equality on related rows and by joins of masks.
3. For arbitrary output maps and **four** logical inputs
   try saving the fifth alternative for a missed request
   as in the [fixed-price construction](collective-colors.md#same-three-logical-inputs-constant-bill).
   Seek all maps with all individual charges up to
   common offsets. Include an efficient repeatable
   program for a specific useful task. What does the
   additional logical input cost? Keep the use of
   spare state distinct from the [test on two states](collective-union.md).
4. Test abstract schedules with direct execution.
   Check universal statements in Lean where practicable.
   Measure setup, repetitions, closing, traffic, matches,
   number of nodes, synchrony and readout. Pursue a pin
   example for a result that fits, with comparison to
   a simple scan of the requests, a plain receiver with
   the same samples, and preexisting code on the same
   guards. Decide inputs, controls, budget and exact
   claim before any pin runs.

Use [the local study limits](collective-protocols.md#initial-allocation).
One study at a time, one thread for proof development and
at most two million live search records per partition,
with fresh tags under `build/collective`. Stop each
search on a resource limit or a failed control. Begin
with in-memory symbolic experiments, using the validated
four-tick edge tables checked against raw ticks. No
changes to RTL, candidate, synthesis or layout.

## Which one-match decisions remain possible?

Two-request exploratory search gives a candidate 37-symbol
program. Test shortest length and repeat against direct
execution. An analogous search on three requests ran
out of reachable states. Strengthen that test. Can a
price which is **equal on every proper subset** rise by
*any* positive integer on the triple? By fixing the other
requests and bundling suppliers this would force every
first increase to have a witness of size at most two.

For a Boolean price mark the sufficient single requests.
On the remainder put an edge between two simultaneous
requests that suffice. Try three obstructions to being
one complete bipartite graph after dropping isolates.
These are a triangle, an induced path on four vertices
and two isolated edges on four vertices. Check the
minimal sufficient sets and the maximal insufficient
sets along with the two endpoints. Price monotonicity
fills the rest. Test a new prediction that the Boolean
case permits exactly the conjunction of two masks, even
if allowed a non-unit step. Compare to the
[proposed retry](collective-colors.md). For higher prices
test a sum of those elementary functions and the cost
of realizing such sums.

Use the same search cap and store one partition at a
time. Preserve both a checkable algorithm and explicit
words for surviving cases. Check reductions used in
any negative result independently. In particular prove
or verify the direction of the price inequalities on
edges and the compatibility of any quotient with
returning all five states.

### A single obstruction suffices

After the exploratory runs, a simpler conjectured proof:
the **only** necessary negative test for classifying
two-valued prices is the two-out-of-three decision. If
a nonconstant monotone predicate has three distinct
maximal failing sets, treat those whole sets as offers by
three new participants. They may overlap. Any one fails
but any two have a strictly larger union and succeed.
This replacement preserves every column of the allowed
kind. Conversely if there are at most two maximal failures
one needs just the two outside tests, possibly the same
test twice. Prove this reduction for every input size.
Keep the other searches as controls. Use a second
independent check of the triangle obstruction. Try proving
the closed table or a smaller invariant in Lean under
the same resource caps. Separate a checked compiler,
a checked finite graph and any remaining host result.

## Exactly two masks

Let E(X) be the total number of E hits on the five
possible starting states for a union X. Require a
permutation on those five states at every X. Use any
finite number of four-tick symbols. Each symbol is a
constant or goes low when at least one specified item
is offered. If E takes just two values then the larger
one occurs **exactly when X meets both of two masks**.
Conversely every such decision is possible with any
positive integral difference in total charges. This
concerns the difference. A freely chosen common cost
pays for the program. The masks may intersect. A
single item in both masks suffices.

In particular these two questions have different
answers.

* Is it possible to charge a premium only if every
  one of two roles has a volunteer? Yes.
* Can the same premium apply whenever any two out
  of three roles have volunteers? No. This holds
  even with repetitions, grouping the roles in
  different masks at different times and making
  the price difference arbitrarily large.

**Aggregate price is not one reading.** The 37-symbol
program below has different charges depending on the
starting phase. It computes a joint change in the
price distribution while keeping all five alternatives
live. A caller must account for that dependence to
use it as a one-run measurement. A receiver that
only needs the answer can read the two mask results
in two slots and AND them. It pays for a local bit
of memory. The exponential obstruction for *first*
matches and the one-bit team table have different
observation rules.

### The shortest one-unit program

Let a and b be the **pin levels** for the masks.
The symbol 0 always passes the low test. Send

```text
000a000a000a0001b0b100010001000110111
```

The 37 symbols take 148 input ticks before launch
and read costs. Five positions vary. In each row
the entries give the outputs on starts 0 through 4.

| a | b | States | C hits | E hits | E sum |
| --- | --- | --- | --- | --- | ---: |
| 0 | 0 | 1 2 4 3 0 | 23 22 23 22 22 | 12 12 12 11 13 | 60 |
| 0 | 1 | 1 2 0 4 3 | 23 22 22 23 21 | 12 12 13 11 11 | 59 |
| 1 | 0 | 3 2 0 1 4 | 21 21 21 22 22 | 11 12 12 12 12 | 59 |
| 1 | 1 | 3 2 4 1 0 | 21 21 23 22 21 | 11 12 11 12 13 | 59 |

To realize a larger step repeat the word. The panel
permutation simply reorders the inputs to each copy.
The same table proves that one arbitrary mask is
possible by using it twice. The shortest-length claim
concerns two independent requests. It allows columns
0, 1, a, b and a AND b, and any permutations and
individual charges, with the stated one-unit gap.
It does not apply to shorter experiments with fewer
starting states.

### Why the two-of-three test suffices

By the [ordered price theorem](collective-choice.md#why-one-inequality-survives)
the larger value defines an increasing predicate on
the supplied set. Any failure is contained in some
maximal failure. If three distinct maximal failures
A,B,C exist, supply any selection of these three
bundles. Supplying no bundle or one bundle fails.
Supplying any two succeeds, since their union strictly
contains each of the two incomparable maximal failures.
Every old column is still legal. Its new mask includes
a bundle precisely if the old mask meets it.

Thus the two-of-three obstruction below leaves at
most two maximal failures. A successful request set
must contain an item outside each. Conversely a
request set containing such items cannot be a failure.
Take the two complements as masks. Repeat one if
there is only one maximal failure. This proves the
claim for arbitrarily many items and any overlaps.

### Exhausting all lengths

[The forward search](../../scripts/collective/five.py)
visits unordered panels of the five raw states at the
symbol boundaries. Keep only edges with distinct
images. There are 185 reachable panels, 86 able to
return. Group by ability to stop at the initial panel,
then refine until each class determines every legal
edge, successor class and E bill. This leaves 59 labels.
The sum on the next symbol depends only on this panel,
since all five inputs are still present exactly once.

For two ordered words, pair the panel labels. Allow
column pairs 00, 01 and 11 and charge E on the lower
word minus E on the higher. Write P for the minimum
price from the start and S for the minimum price back.
On an edge u→v with cost c both

```text
P(u) + c − P(v) ≥ 0
c + S(v) − S(u) ≥ 0
```

where finite. At the initial pair both potentials
are zero. Either expression sums to the final price
difference of a complete program. **A tie requires
every edge to have zero slack** and every visited pair
to satisfy P+S=0. No bound on length or on the size
of a positive price difference is needed.

Run eight copies, one per subset of the three bundles.
Try all nine legal column types. Enforce a tie from
each pair of bundles to full supply and from each
singleton to empty supply. Keep one further bit
indicating whether full versus empty has ever paid
positive slack. Reject an irreversible collision
on any copy. The eight initial labels with that bit
set would be a witness. Breadth first search closes
after 78,141 records modulo permutations of the
bundles. No such return exists.

The separate shortest-path check on two requests
keeps price differences from the empty row explicitly.
Prune when any ordered pair's remaining bill is less
than S, or no ordered return exists. Identical records
admit identical continuations. The first solution
has width 37. Additional negative controls forbid
three necessary requests (5,345 records), two
disjoint edges (172,357) and a path with three edges
(739,952). The maximal-failure proof makes these
three extra exclusions redundant.

### Independent check and scope

[The second check](../../scripts/collective/five_check.py)
uses individual clock transitions, no grouping of
panels, no sender symmetry and only S. Find every
legal column by checking all 256 Boolean tables
against the union law. Allow 1 to denote a present
item here. This reverses the indexing convention
of the first search. It inspects 589,970 reachable
records, 708,872 viable steps and 18 steps ending
at the initial panel tuple. None ends with a
positive difference. Both checks are host searches.
They use the same physical recurrence, starting
states and logical task.

```sh
python3.12 -B -m unittest test.test_collective_five
PYTHONPATH=scripts python3.12 -B -m collective.five
PYTHONPATH=scripts python3.12 -B -m collective.five_check
```

The result is for the four-tick encoder, the specified
feedback delays, returning permutations and exactly
two total E prices. Allowing a third value, an earlier
read, fewer live inputs, a different guard or changing
the time basis can change the answer. No physical
frequency or layout conclusion follows.

### What has been proved in Lean

[Maximal](../../Pinwheel/Collective/FiveMaximal.lean)
proves the maximal-failure reduction for arbitrary finite
sets. [Language](../../Pinwheel/Collective/FiveLanguage.lean)
connects increasing prices and repetition to the indexed
guard definitions. [Pair](../../Pinwheel/Collective/FivePair.lean)
checks the 37-symbol construction and every positive
integral step by repetition. [Bundles.classification](../../Pinwheel/Collective/FiveBundles.lean)
is the equivalence for any predicate with at least one
failure, conditional on the checked pair order and
`Five.Excludes`. The latter is precisely the finite
alphabet, unbounded length two-out-of-three obstruction.
A constant high predicate alone is excluded from that
statement so that the constant price cannot masquerade
as a premium that was never compared to the low price.

[Graph](../../Pinwheel/Collective/FiveGraph.lean) and
[Floor](../../Pinwheel/Collective/FiveFloor.lean)
use just the suffix potential S. Label zero means
there can be no return. Every path to a permutation
in the atlas lifts to a path in the labeled machine.
[Corners](../../Pinwheel/Collective/FiveCorners.lean)
shows that a tie remains tight after each symbol.
[Progress](../../Pinwheel/Collective/FiveProgress.lean)
uses the six ties and a single bit for the possible
premium. [Symmetry](../../Pinwheel/Collective/FiveSymmetry.lean)
proves that a closed set of records containing
the start and avoiding the bad return suffices.
Successors may be given up to simultaneous permutation
of the three singletons and their complementary pairs.
These lemmas still need concrete data. Try checking
them on the 59-label machine and 78,125 records
obtained with S alone. Measure the cost separately in
the witness build. If necessary optimize the format or
reduce the set of checks with a proved stronger invariant.

### Checking several columns at once

[Book](../../Pinwheel/Collective/FiveBook.lean)
specifies an explicit comparison on each of nine
columns at every row. Each pair of labels admits some
of 00, 01 and 11. Pack the admissible combinations for
a return and for a tie into three bits each. Each
combination can occur on a known subset of the nine
columns. [Filter](../../Pinwheel/Collective/FiveFilter.lean)
checks those subsets and intersects the seven
conditions. [Masked](../../Pinwheel/Collective/FiveMasked.lean)
proves that checking the remaining columns and their
links suffices to meet the original requirement.
[The table](../../PinwheelWitness/FiveFilter.lean)
has been checked on the full six-bit range. Try
512 batches of 153 rows with at most 90,000 rows
generated and the earlier single proof thread.
Expect 78,125 rows and zero forbidden returns.
