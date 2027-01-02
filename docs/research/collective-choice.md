# A program chosen by everyone

A group has one open-drain input X to the
[two feedback guards](collective-feedback.md#the-two-drives-and-the-extra-two-clocks).
Each participant knows one private Boolean per question. No sender
has to know the current state. Can the participants choose between
two programs by unanimity, update the state and also count different
things on the two guards?

**Yes, with one restriction.** If both options preserve all five
possibilities, unanimity cannot raise the total number of E matches
summed over the five possible starts. Let just one option identify
two states, and even this restriction disappears.

The sum here is a test of *programmability*. Just one path actually
runs. E can increase on that path while falling on another. The
entries being programmed are matches relative to a fixed base.
Hardware sees only nonnegative counts. At the end of a program the
reader can recover both signed totals and the final digit from
[just two timestamps](collective-readout.md#connecting-the-program-to-the-pins).

## Exactly what a command means

* Pick two maps f, g from the five phases to themselves. Neither
  has to respect any order. Pick four integer vectors xC, xE, yC, yE,
  each with five entries indexed by the **incoming** state.
* Everyone sends L for zero or H for one. Same length, with ones
  in L also present in H. Each symbol b contributes three copies of
  b then a low boundary at the guards. Thus X executes H on unanimous
  one and L otherwise, including when many senders choose L.
* On L the machine moves from i to f(i) and spends (C+xC[i], E+xE[i]).
  On H it goes to g(i) and spends (C+yC[i], E+yE[i]). We choose the
  length and the two offsets C,E. Both choices and all initial states
  must share them.

[Choice.law](../../PinwheelWitness/Choice.lean) gives an if and only if
over *all* finite words in the four-tick model. The sole condition is

\[
 f,g\text{ both bijective}\quad\Longrightarrow\quad
 \sum_i y_E[i] \leq \sum_i x_E[i].
\]

For example, retaining the state in both cases and counting
unanimous approvals on C is possible. Counting them with a positive
increment on E from every start is impossible under this encoding.
Count failures on E and subtract from the known number of questions,
or change one option to forget a distinction. This illustrates why
the restriction concerns an interface to an instruction, rather
than the Boolean function that a longer protocol can compute.
Even with both maps reversible, a transfer of one match from
entry 2 to entry 1 of E is legal.

[Choice.uniform](../../Pinwheel/Collective/ChoiceAlphabet.lean)
(in the [witness package](../../PinwheelWitness/Choice.lean) as
`instructionSet`) strengthens the test to any **finite list** of
such commands. A common length and two common offsets exist exactly
when every member passes separately. In fact all triples sufficiently
far inside the [five-state rate triangle](collective-weights.md#programming-length-and-both-charges-exactly)
work. Take the maximum of the required margins. The triple
(16m,9m,5m) has slack m on every face. A common suffix can pad each
pair even when the two choices exit in different states.

## Why one inequality survives

Consider a permutation program from all five starts at once.
At every prefix the five states must still be different. A common
suffix cannot separate equal states. Record the unordered set of
possible states on each of L and H. Each symbol pair is 00, 01 or
11. The score on this edge is the total E matches made by H less
those made by L, including matches still in the output pipeline.

The [order certificate](../../PinwheelWitness/OrderPrice.lean) reduces
the 185 sets to 83 labels. On every distinction-preserving edge the
label predicts the next label and the E bill. For each of the
83² label pairs check a three-bit potential. On **each** allowed
edge the score is at most the increase of the potential. Sum along
a path. The total excess is at most seven. Iterate the same
permutations eight times, permuting the starting states of the
next copy. The excess is now eight times the original integer so
the original was at most zero. [The proof](../../Pinwheel/Collective/OrderPrice.lean)
checks the reduction, every local bound and the iteration.

Four alternatives really differ. For starting states 0,1,2,3
the ordered words below preserve the four as a set. E rises by one
in total. Both words merge the extra input 4 with input 0.

| Word | Destination of inputs 0–3 | E on those inputs | Total |
| --- | --- | --- | --- |
| `1110001010011011111` | 2 3 1 0 | 4 5 5 6 | 20 |
| `1111011011011011111` | 0 3 2 1 | 5 5 5 6 | 21 |

This threshold at **five** differs from the change at **four**
for the [cost of retaining alternatives](collective-weights.md#a-price-for-keeping-four-alternatives)
on one word.

## Why it suffices

First obtain complete control of the charge common to both choices.
[Palette](../../Pinwheel/Collective/Palette.lean) contains one
identity word for every subset of the five starting states, twice.
The first table spends (30,16) plus one C match precisely on the
chosen subset and lasts 53 symbols. The other spends (35,18)
plus one E match there in 60 symbols. Stack the sets
`{i | desired[i] > j}` for consecutive levels j. Subtract the
minimum of each vector first for signed prices.

For a map known before transmission, choose a 24-symbol suffix
implementing it. Each path costs 9–16 on C and 4–8 on E by the
[single-path bounds](../../Pinwheel/Collective/ChargeBudget.lean).
Precharge the difference to (16,8) plus the desired increments.
The [universal theorem](../../PinwheelWitness/Choice.lean) gives
the following exact costs, uniform across **all** maps and prices
with entries in [0,a] and [0,b].

| Length | Base C | Base E |
| --- | --- | --- |
| 635 + 53a + 60b | 366 + 30a + 35b | 192 + 16a + 18b |

Thus 748 symbols suffice when both outputs have binary increments.
This solves one command. Selection by the wire adds a new problem.

[Six checked pairs](../../Pinwheel/Collective/ChoiceWords.lean)
suffice to generate all legal selections. Write Cᵢ for one match
at start i and Eᵢ likewise. Subtract the lower price vector by
a shared prefix. The following describes the remaining difference.

1. Two pairs of length 95 and 82 preserve all states and give
   G₀₁ = C₀ + E₀ − E₁ and its negative. Common permutations before
   and after give ±Gᵢⱼ for i different from j. For k distinct
   from both, Gₖⱼ − Gₖᵢ transfers one E match from j to i.
   Subtract the transfer from Gᵢⱼ to get Cᵢ alone.
   A third pair, length 51, gives −E₀. These generate
   [all allowed differences](../../Pinwheel/Collective/ChoiceDelta.lean)
   without changing either map.
2. A length-59 pair does nothing on L and exchanges 0 and 1 on H.
   Its total E difference is zero. Use the previous generators to
   cancel every individual price difference. A common exchange
   reverses which branch acts.
3. The last two pairs (20 and 32 symbols) merge input 0 into 1 on
   one branch while preserving the other. A subsequent common
   charge on state 0 touches one path on the preserving branch
   and none on the merging branch. It changes the total difference
   by any integer. We can now correct the remaining individual
   entries even for a positive total E difference.
4. Relabel, compose and use [assignment by exchanges and
   collapses](../../Pinwheel/Collective/Transform.lean) to get any
   pair of unpriced maps. When f(i)=f(j), first merge i into j
   on that branch. Following with f still computes f, and that
   first merge lets us pay arbitrary differences. The same applies
   to g. This proves [sufficiency](../../Pinwheel/Collective/ChoiceChange.lean).

## Putting commands together

The [interaction language](../../Pinwheel/Collective/ChoiceSequence.lean)
has a question (two ordered words and a private answer function),
a command (a question and its checked effects) and concatenation.
A participant may compute an answer from any local information.
The two options and clock positions are common knowledge. There
is no request to each sender to branch on the live state.

For two successive effects (f,x), (g,y), the composite is

\[
 (g \circ f,\ x + y \circ f).
\]

The second price uses the output of the first transformation.
`Question.unanimous` proves that pointwise resolution of entire
streams gives precisely the selected words, for any nonempty list
of owners. `Command.seq` proves the composition rule above,
including the wire. `Command.execute` gives both totals as the sum
along the selected path plus one common base per instruction.
For example, let f on zero and g on one set the state to the
corresponding bit. A charge for input one counts common slots.
A second charge just for the transition from zero to one counts
their runs. Neither sender has to know whether a run just began.

A launch symbol starts both waits. Four more symbols take the
pair to phase zero. After m commands of length n, five ones
read the state on U and return it to its original phase. Discard
the first tap of those five. The last four are the distinct
[signature](collective-feedback.md#five-states-and-two-codebooks)
of the final state. Total source bits are **10+mn**. The extra
cost of header and read is **4 C and 3 E**, independent of state.

[Weight.program](../../Pinwheel/Collective/WeightClock.lean)
proves the final U read and the exact two residual match budgets
from histories of two Ready engines. The hypotheses include the
instructions already armed, the launch, the pre-edge feedback
wiring, the raw X samples with exactly four guard clocks per
symbol and at least one logical credit left on **each** guard.
It counts pending matches at the raw test, two clocks before the
decision. The physical remaining register can still include a
decrement in flight. Supplying the TX samples, counting completion
clocks and observing them from outside are separate obligations.

The finite-state part also gives a direct realization of
width-five permutation branching programs. In [Barrington's
theorem](https://people.cs.umass.edu/~barring/publications/bwbp.pdf)
these suffice, with polynomial length and repeated tests of inputs,
for bounded fan-in logarithmic-depth circuits. We use the
published 1989 result here for context only. A test of one
owner's bit uses constant-one answers from the others. A test of
a conjunction needs no such serialization. This is a connection
in the unbounded model. Polynomial length alone gives no useful
hardware budget. The added results here concern the fixed guard
profiles, ordered selection, simultaneous weights and costs.

## A shorter compiler using a five-cycle

The [executable compiler](../../scripts/collective/unanimity.py)
implements the same specification by a different construction.
We want a price p after some shared decision to give any
prescribed difference r with sum zero. Insert a pair T whose L
is identity and whose H is a five-cycle ρ. A subsequent shared
price deposits p(i) on L and p(ρ(i)) on H. Solve

\[
 p(ρ(i))-p(i) = r(i)
\]

by adding r around the cycle starting with zero. The last equation
holds exactly because the sum is zero. The price spread is at
most twice the largest absolute r, since the shorter arc between
any two of five points has at most two steps. Do this on both
channels at once. Subtract the remaining common error on both
branches with one prefix.

T lasts 73 symbols and has ρ(i)=i+3 modulo five. L spends
(42,23) on every path. H spends (42,41,42,43,42) on C and
(22,22,24,24,23) on E. Total differences are zero. Make the
rest of the program compute f on L and g after undoing ρ on H.

* For two permutations pick a representative of the relative
  permutation's cycle type. Six nontrivial types suffice.
  Common permutations before and after obtain the intended maps
  in at most 120 symbols with zero total differences. Prefix
  the required copies of the first three identity pairs above
  to fix each total. The E total can only decrease.
* Otherwise do the merging operation first. One branch uses a
  25-symbol program opposite 25 ones, the other a 32-symbol
  program opposite the quiet identity. Insert a price after the
  first operation on one state which only the preserving branch
  can still reach. Either total can now be adjusted exactly.

The first sample of 13 programs reached 10,111 symbols before
padding. Joint alignment gave (10,198, 5,875, 3,091). These are
examples. The next bound applies to any binary prices.

## Two arbitrary binary commands fit

`binary(lo,hi)` uses **(26,500 symbols, 15,480 C, 8,180 E)** as
the common budget, even if the next command is unknown. Desired
binary entries add to these base charges. Two commands, launch
and read use 53,010 source bits. With one spare credit, 30,967
on C and 16,366 on E cover all paths. Each number fits 16 bits.
A session still needs service, synchrony and a terminal protocol.

Here is the bound for the compiler at `40457122`. Sizes below
count the 53-symbol C layers and 60-symbol E layers separately.
Always measure a price vector by its spread (largest less smallest).
An arbitrary constant is free at this step. Delete these layers
and call the remaining word the core. No layer changes the state.

| Case | Core length at most | C layers | E layers |
| --- | --- | --- | --- |
| Both permutations | 923 | 107 | 98 |
| At least one merger | 130 | 216 | 133 |

For two permutations there are at most five copies for each total
difference, costing up to 5×95+5×51 symbols on top of T and 120.
On L those copies have combined spreads at most (25,15). They
contribute absolute differences at most (5,10) on any path.
The 120-symbol part consists of two common permutations of length
at most 24 and the representative. Each common program has spreads
at most (7,4), each representative at most (2,2) on L with
individual branch differences at most (2,2). Thus L has spread
at most (17,10) in this part. Only the final common permutation
contributes to the difference, besides the representative, giving
absolute bounds (9,6). Add (1,1) for the requested difference
and (1,1) for T. The residual has absolute values at most (16,18)
including the copies. The cycle consumes at most (32,36) layers.
The prefix needs at most (1,1)+(25,15)+(17,10)+(32,36).
Together these fit the first row.

With a merger the low-only program spends (10–17,5–9) opposite
(10,5). The high-only program spends (12–22,6–11) opposite
(18–19,9–10). These intervals follow from the single-path bounds
and the two fixed words. Either program may be empty, contributing
zero in that case. The resulting path differences have absolute
values at most (14,8), even for different inputs. Adding T and
the target gives at most (16,10). The totals need corrections
of at most (75,45) since T's totals agree.

The missing-state price uses at most (75,45) layers. Only **one**
of the five residual entries changes, because the preserving
branch is still a permutation and the other branch misses that
entry. Integrate along the four remaining edges. Any two points
are joined by at most four such edges, giving (64,40) layers.
For the final common prefix use whichever branch saw **none**
of the missing state. That price is constant on it even after
normalizing. Its other core charges have spreads at most (12,7),
including T. Add (1,1) for the target and (64,40) for the cycle,
then add all three estimates to obtain the second row.
When both effects agree, a single economical program needs at
most 24 core symbols and (8,5) layers, also within this row.

[Estimate.align](../../Pinwheel/Collective/ChoiceBudget.lean)
proves the remaining arithmetic and the common padding step in
Lean, given the table limits, the raw core and the two checked
effects up to a common base. The three baseline slacks are at
most (1,935, 7,332, 868), including the subtraction of the desired
binary entries. The target has slacks (1,960, 7,360, 880).
The differences exceed the required margins (12,22,2).
The combinatorial layer count argument above and correspondence
of the Python compiler to it are outside that theorem.

## Reproduce

```sh
LEAN_NUM_THREADS=1 lake --no-cache build PinwheelWitness.Choice Pinwheel.Collective.WeightClock Pinwheel.Collective.ChoiceBudget
python3.12 -B -m unittest test.test_collective_charges test.test_collective_unanimity
```

The [charge tests](../../test/test_collective_charges.py) check
the stack and single-program compiler. The [selection tests](../../test/test_collective_unanimity.py)
include every pair of permutations at the unpriced stage, both
orders of merging, all 25 pairs of image sizes, a forbidden
command, the four-state exception, the fixed words used in the
bound and raw executions of padded programs. They do not
enumerate all binary price vectors for all pairs of maps.
See the [journal](journal.md#2026-12-30--programs-selected-by-unanimity)
for the local experiments.
