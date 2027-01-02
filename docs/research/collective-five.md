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
[FiveMachine](../../PinwheelWitness/FiveMachine.lean)
checks the concrete labels and potential against the
185-panel atlas, including all edges usable in a
return. The proof needs a cover, so it never assumes
the generator enumerated just the reachable states.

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
has been checked on the full six-bit range.

[Closure](../../PinwheelWitness/FiveClosure.lean)
checked 78,125 rows in 512 batches of up to 153.
The slight change of count from the original host
search reflects storing the strict-increase bit
relative to S alone. [Five.twoMasksOnly](../../PinwheelWitness/FiveClassification.lean)
discharges both remaining assumptions. The Lean
kernel checks the table, all links and all arithmetic.
There is no trust in the word search or a native
decision oracle. The bound on **minimum width** for
the two-item program is still a host search result.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build PinwheelWitness.FiveClassification
```

### Getting the price on one run

Here are two ways to get a real measurement out of
the five hypothetical starts. Test both. First, if
an E total profile is available at all, can it be
spent on any chosen starting phase? Can the other
four updates, all C charges and the distribution of
E on each row be specified independently up to
the single total per row and global offsets? Use
the [two-way compiler](collective-choice.md)
on outside tests in descending order of set size.
An adjustment then touches only smaller rows still
to be programmed. The test is active low. Check the
polarity and transport of charges through permutations.

Second, make all four output permutations in the
37-symbol example into five-cycles. Repeat the same
request five times. If successful the inputs see
the same total on a single execution from **every**
start, and the start is restored for free. Can this
also equalize C, so that the two bills together
contain exactly the answer? Test the five-cycle
condition on the word before correction, consider
a single common suffix and then allow the three
nonconstant masks. A correction on one mask can
equalize E, alter C and change permutation parity.
Search ordered pairs of returning panels with tied
E at every step in the suffix-potential sense. Try
a common relabeling after these corrections. Look for
shorter programs by inspecting alternative shortest
cores and varying the alignment. Compare the complete
per-pair cost with the direct [coverage fold](collective-union.md),
two sampled bits and a receiver with one local bit,
and the general compiler. Require all five outputs,
both prices, every input combination and raw tick
agreement. Keep the two-million-record
search cap per partition (stop at 1,950,000),
bounded single-thread runs and fresh tags. No claim
of shortest width beyond a stated search space.

### How many times must we discard a distinction?

Fix four logical inputs and keep all five possible
outputs. Use two kinds of layers. A reversible layer
must permute all five physical states on every request
set. A merge layer is one fixed identification of two
states. Conjecture that for arbitrary tables of maps
and integer prices the **exact** number of merge
layers is the maximum over rows of four minus the
number of distinct outputs. Try using only one kind
of merge in the whole compiler. A row can skip it by
routing the unused input to the discarded position.
In a row that needs to lose one distinction, first
split two inputs by assigning one to an unused output.
All other rows remain independently configurable.
Pay the balancing charge on the unused input of
the first reversible layer. This counts an abstract
library operation. A raw symbol or an arbitrary
singular map can have a different loss of rank.

Test all 625 four-to-five maps at each feasible
layer count. On at least one common table require
every rank from one through four and both positive
and negative relative fees, including unequal E
totals. Check the compiled example on raw clocks
for all four starts and the full table. Reject a
missing fee or fifth logical input, wrong order
and incompatible totals on a reversible layer.
Limit the examples to at most three million
four-tick symbols per table, all charges small and
all scripts in memory. Include one compositional
test with overlapping participant requests. This
is the ideal recurrence. Check the packet limits
separately and specify another budget before any
public-pin run.

## Two different counters on a single execution

One can preserve all five alternatives, update the state
by any requested permutation, hold the other counter
constant and get the same answer on **every starting
state**. The choice of counter matters.

* **C can count any function** from request sets to
  natural numbers, including any two of three roles.
* **E can count a two-valued decision with any positive
  step exactly for a conjunction of two masks.** In
  particular it cannot count any two of three roles.
  That impossibility still holds if C is allowed to vary.

The same nonnegative base is added to the answer on
every request and every start. The input roles may be
supplied by overlapping groups of participants. Their
union selects the row. [onC and onE](../../PinwheelWitness/FiveMeter.lean)
use the exact [Count](../../Pinwheel/Collective/FiveMeter.lean)
contract on the indexed guards. To require the premium
on every start, the E sum must rise by five times the
step. If the sum rises by just one, one can instead
put that whole increment on a **chosen** start, with
all other charges unchanged.

### Redistributing charges and changing the state update

[reversibleLaw](../../PinwheelWitness/FiveMeter.lean)
also applies to prices with **more than two values**.
Prescribe a permutation and ten integers per row,
one C and one E charge for each of the five possible
inputs. Allow a common offset for each counter.
The table is realizable exactly when the sum of its
five E entries per row, up to a constant, is obtainable
on some reversible program. Deciding which profiles
occur for more than two values is a further problem.

1. [Rows](../../Pinwheel/Collective/FiveRows.lean)
   realizes any such table with a common E sum.
   Start with a common operation. Visit the subsets
   with supersets first. A test on the complement
   of X sees a high pin exactly on the subsets of X.
   This includes X and misses all the earlier rows.
   Use the existing two-way codebook to keep the
   low branch unchanged and correct X on the high
   branch. The required change in E sum is zero.
   The adjustments to C are free to vary.
2. [Returns](../../Pinwheel/Collective/FiveReturns.lean)
   recovers the actual update and fees of an arbitrary
   reversible word. For each row let g be its permutation
   and f the one we want. Prepend the permutation
   g⁻¹ ∘ f. Subtract the fees that the suffix will charge
   at that **new** input from the requested fees.
   The five suffix E entries are merely reordered.
   Their sum cancels the varying part, leaving a common
   E sum. Step 1 implements this whole prefix. The
   [composition proof](../../Pinwheel/Collective/FiveTotals.lean)
   accounts for both counters.
3. When necessary add an identity prefix with enough
   matches that both offsets are nonnegative. All
   charges on the actual hardware recurrence are
   natural numbers.

This is a language result. There are 2ⁿ rows for n
request items. Even one ordered choice can cost many
symbols. No claim of efficient evaluation for arbitrary
tables follows, nor does a match total by itself
supply a public readout.

## One reserved input

[allFour](../../PinwheelWitness/FiveFour.lean)
proves that **every** table on the first four starting
states can be compiled. There is no restriction on the
integer C or E charges on any of them. The output can
be any of the five states. There are two common natural
offsets for the charges. Even deciding any two of
three roles on E, forbidden on all five with reversible
outputs, can be done while preserving four.

This use of a spare input needs no change to a guard.
When the row must preserve the four logical starts,
extend its update to a permutation on all five. Pay
the negative of the sum of the four relative fees on
the fifth input. The total E charge is now balanced,
so [the row compiler](../../Pinwheel/Collective/FiveRows.lean)
applies. The fifth input must really be unused.
For sequential use, keep the four outputs inside the
next command's input set or explicitly route them there.

### Exact number of elementary merges

[exactMerges](../../PinwheelWitness/FiveFour.lean)
also characterizes the number of interventions needed
when rows need to identify states. Keep the reversible
tables programmable, but allow only the same single
merge 4 → 0 between them. If X indexes rows, put

```text
rank(X) = number of distinct outputs on the four inputs
least merges = max over X of (4 − rank(X)).
```

A permutation preserves this [rank](../../Pinwheel/Collective/FiveRank.lean).
One merge can reduce it by at most one. For the
converse, start from the requested maps. On a row
with a duplicate, [split one input](../../Pinwheel/Collective/FiveSplit.lean)
off onto an unused output. The number of different
outputs increases by one. A row already at full rank
can use an unoccupied position for the extra input.
[Rename the pair](../../Pinwheel/Collective/FiveUnmerge.lean)
so the next fixed 4 → 0 does the required work.
The inverse naming is applied after the merge.
Repeat independently on every row at once. The
[composition](../../Pinwheel/Collective/FiveLayers.lean)
loads all relative prices at the first table, then
pays constant bills. It needs m+1 reversible tables
and m merges. Any budget above the minimum works.

The bound is exact for this operation set. Unrestricted
singular instructions could discard several distinctions
at once. It is a count of prescribed state updates,
separate from symbol length, raw clock cost, match
credit and the cost of a particular implementation.

## Compiling a register and both bills

The [host compiler](../../scripts/collective/register.py)
and its [raw-clock checks](../../test/test_collective_register.py)
give the following costs. Signed fees in the source
are relative to the common C and E offsets shown.

| Inputs | Requested operation | Merges | C | E | Symbols | Raw clocks |
|---:|---|---:|---:|---:|---:|---:|
| 4 | Four rows spanning ranks 1 to 4 | 3 | 5,514 | 2,928 | 9,556 | 38,224 |
| 5 | Preserve all, put the extra E on start 3 only | 0 | 2,809 | 1,491 | 4,872 | 19,488 |

The four ranks have 5, 140, 360 and 120 maps from four
inputs to five. The tests check every one at each of
the four merge budgets and the two complete programs
at each input. The five-start request has two roles.
A participant supplies any subset. The extra match is
paid exactly on a hit in both roles. This handles the
full transition and fee contract but is expensive.
These are recurrences without launches or finite
stream and credit accounting.

### Shortening the repeated measurement

Appending separate C and sign corrections to a
shortest premium word gives a five-cycle on all
four rows in 355 symbols. Five repetitions cost
1,775 symbols, 7,100 clocks, C=1,034 and E=568
plus one on success. This measures the answer
from any starting phase. It has the same E fee
on **all** inputs of the register, unlike the
chosen-phase test above.

Try directly searching for a single tour. Keep
all five states reachable on return, equal C sums,
E premium one and every row a five-cycle. First
solve the relaxation with just the relative signs
of the permutations. Track the four unordered
panels and the three differences of each price.
Build the graph with E only, trim against the goal,
then search for C and sign balance. Use projected
bounds on subpaths if needed. To lift a witness test
whole words and all 120 common closing permutations
or retain all shortest paths reaching a relaxed
optimum. If that fails, continue at longer lengths.
Check direct four-tick execution, compare with the
earlier construction and identify what the minimum
covers. Use the same cap of 1,950,000 live records
per search partition and one search at a time.
Limit host search time for this investigation to
20 minutes. Any demonstration on public pins will
need its own feasibility and validation decision.

### Is balancing both counters the expensive part?

The direct search reached a complete tour of 323 symbols
in the stronger contract. Next remove equality of the
four C sums. Keep the threshold on E, the five-cycles
and the four input rows. Compare the shortest possible
lengths and the C charges paid on each. This relaxes
the information available via C. Do not infer any
privacy on a public wire even when both charges agree.

As an alternative, run one program per role test, use
only **the first** repetition to earn a premium, and
set the other four controls to a constant. This costs
more control and may be unable to give the same total
on every start. In fact a unit aggregate E difference
is too small to give a unit difference on every input.
A more promising design is to drive a few different
permutations in succession whose net action is identity,
with the unit difference concentrated on one **known**
start. Compare with the five repetitions and with the
4,872-symbol register implementation, holding the
register update fixed and disclosing which inputs have
price contracts. Stay with the existing search budget
and direct clock checks. No shortest claim for these
other templates without a lower bound.

## Minimum lengths for one repeated tour

Fix the four possible joint offers AB, B, A and empty,
in that order. Each column is a constant, an A or B
test, or a test for either. Require a five-cycle for
every offer. The **same** offer and word are used five
times. The starting phase is arbitrary. The five starts
each visit all five phases and return to their original
phase. Thus the charge on one run equals the sum over
starts on one copy. This gives one extra E match iff
both roles are present. No preparation for the starting
phase or final decoding is included.

| C contract | Minimum symbols per tour | Raw clocks for five | C on the four offers | E |
|---|---:|---:|---|---|
| Arbitrary | 68 | 1,360 | 205, 200, 204, 197 | 108, 107, 107, 107 |
| Equal | 323 | 6,460 | 943 throughout | 520, 519, 519, 519 |

The [first answer](../../scripts/collective/tours.py) is
also the start of [another protocol](collective-histogram.md).
The extra information in C may be useful. Both are long
relative to the 24 symbols per two-skill group, less
three once, in the [coverage fold](collective-union.md).
That one counts runs too. It has its own two-state
input and update, and does not preserve an independent
five-state computation. Sampling two group bits in a
receiver with local logic is simpler again.

### What was exhausted

The [host search](../../scripts/collective/tour_search.py)
establishes a minimum **only under this repeated-tour
contract**. This is a computational lower bound. There
is no Lean proof of this enumeration. Starting from
a stored length limit, the search uses no letters of
the candidate. Reproduce with

```sh
PYTHONPATH=scripts python3.12 -B -m collective.five_sweep
PYTHONPATH=scripts python3.12 -B -m collective.tour_search
python3.12 -B -m unittest test.test_collective_register test.test_collective_tours
```

* Track each offer's unordered reachable panel and
  E difference from the empty offer. Reject only a
  lost return or a comparison whose required E
  difference is below the minimum over ordered
  suffixes. Of 23,448 records, 14,926 have a path
  to the target. Keep the 18,022 edges.
* Each edge carries three relative C charges and
  three relative permutation signs. The latter use
  sorted state indices as the ordering at both
  ends. All five-cycles are even. The resulting
  relaxed search requires equal signs and, when
  requested, C differences zero.
* For that case assign each edge cost 1 plus a linear
  combination of its C differences. The combination
  must sum to zero on every successful path. Verify
  a potential at the goal is zero and that at the
  source of each edge it is bounded by edge cost
  plus the next potential. Then **prefix length plus
  the combination already spent plus the current
  potential** bounds final length from below. The
  coefficients affect pruning only.
* Forward and backward distances give necessary
  remaining lengths. Restore all possible **ordered**
  states for each row, layer by layer, up to the length
  limit. Only identical charges relative to empty
  where required, panels, signs and ordered images
  can share continuations at one length. Revisits at
  different lengths remain distinct. Test all four
  permutations. Check the winners with raw clocks.

| Contract | Relaxed minimum | Last length without a tour | Ordered final records there | Records at minimum | Four five-cycles |
|---|---:|---:|---:|---:|---:|
| E alone | 58 | 67 | 664 | 1,076 | 18 |
| C and E | 320 | 322 | 76,337 | 241,046 | 1,434 |

Counts are retained final records, not numbers of words.
For example 100,800 shortest sign-balanced words at
320 collapse to 3,771 final records. None works.
