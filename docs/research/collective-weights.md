# Can a feedback program report its past as well as its final state?

The [phase compiler](collective-scale.md) at `ee7515a4` exposes
two numbers in addition to the finite state. Each guard has used
some of its matches when the data ends. For instance one left shift
appears to spend an extra C match if and only if the current row is
left. Repeating the shift k times restores the state. Can we count
visits, decisions or transitions *while executing a program*, then
recover their sum from a public event without reading the path?

## Experiment

1. Determine when the two weights are independent. Look for a
   potential on the states, including intermediate states, whose
   difference accounts for a linear combination of the two counts
   and the program length. Check every framed command, then try
   general words with the same endpoints. Preserve short witnesses.
2. Try to synthesize a state update and a charge chosen separately
   for each incoming state. Start with the [five phases](collective-feedback.md).
   The roles may supply different operands. Check whether control
   of the charge can survive arbitrary concatenation, unchanged
   durations per command and masking by another owner.
3. Check whether one or both guard completion times really recover
   these charges. A match budget alone does not guarantee that one
   guard's release has no effect on the other. Include the full tail,
   startup, readout and cost of loading the program. Seek a specific
   useful automaton and compare a direct encoding.
4. Look for a general proof, and a counterexample to each proposed
   invariant beyond its hypotheses. Reuse the [local allocation](collective-protocols.md#initial-allocation).
   First investigate with raw recurrences, small graph traversals
   (up to a few million branches each) and Lean proofs. Limit first
   pin tests to 500,000 further RTL chip edges and a small gate
   sample subject to throughput. Stop on resource pressure or any
   unexplained discrepancy. Keep the layout, interface, scripts
   and clock contract fixed across comparisons. No physical claims.

[The low-tail study](collective-readout.md) gives the actual
calendar program, an exact terminal read for both counters and
the sharp limit of twelve distinguishable phases.

## First application to try

Each contributor has a bitmap of usable times. Compute the total
number of jointly usable slots and the number of distinct contiguous
windows. This distinguishes a single run of ten from ten isolated
opportunities, even when no one knows where the other participants
are available. Let the state be the last joint bit. Seek short
nested words encoding zero and one, so that driving bitwise AND on
any number of streams presents the word for their joint bit. Require
each word to end in the phase for its bit from either incoming state.

If B(i,j) records the two match counts for that transition, start
and end at zero with a trailing zero symbol. For N common slots
in R runs, the charge above the all-zero schedule should be

\[
 N [B(1,1)-B(0,0)] + R [B(0,1)+B(1,0)-B(0,0)-B(1,1)].
\]

Check for linearly independent coefficients and then try to recover
the two totals from the two public completions alone. Compare the
same goal with exporting the bitmap and scanning it locally, with
two independent count programs, and with a serial conversation.
Look for shorter encodings, earlier failure and ambiguity at the
trailing zero. Keep the allocation above.

## The cost of retaining alternatives

The unrestricted five phases break the apparent relation between
the two totals on the framed commands. A pair of equal-length
identity words in `weight-pilot-02` suggested that even one state
could be charged independently of all the others. But few short
words can add a match to every possible subset of input states on
both channels. Is this scarcity intrinsic?

Use the same guard pair as at `702ea3e5`. First try short words
using the exact graph and verify every selected word on raw ticks.
Seek a construction which can charge a whole vector in a fixed
number of symbols, including when another party decides whether
to apply the transition. Preserve length, mask, input phases,
counter ranges and timing assumptions. Compare a finite compiler
with programming one state or one weight at a time.

For a lower bound, follow all possible states at once. Two states
cannot become distinct again once they coincide. A program ending
in a permutation must therefore travel through sets of distinct
states. Compute the exact region of long-run average match counts
using cycles and integer potentials on these sets. Compare one
known path with maintaining all five alternatives. Check which
boundaries are attainable and whether they leave room to compute.
A limitation only on a particular family of opcodes is weaker than
a restriction on every raw program.

Keep the [shared local limits](collective-protocols.md#initial-allocation).
Use single-process graph checks, up to two million live weighted
states, split larger joins by intermediate states and stop on
unexpected behavior or memory pressure. Use small exact certificates
in Lean where possible. No additional simulation allocation for
the mathematical search.

## A price for keeping four alternatives

Use the [five-state pair](collective-feedback.md#the-two-drives-and-the-extra-two-clocks)
without its command frames. One symbol is four guard ticks (eight source
clocks). C tests X and V for low at stride six. E tests X low and U high
at stride eleven. Count their matches at the raw sample, including those
still in the pipeline. A finite stream has a limited number of each.
This is a cost in stream reservations. There is no energy measurement.

Let a program of n symbols permute a chosen set of k initial states.
Run it from each of them. Write C and E for the *mean* numbers of hits
over these k paths. The [count table](../../Pinwheel/Collective/Weight.lean)
reduces each hit to the actual tests on all four ticks. The inequalities
are exact at each n, even when a program rearranges its inputs.

| Alternatives | Necessary inequalities | Vertices for (C/n, E/n) in the limit |
| --- | --- | --- |
| 1 to 3 | C ≤ 2E, 3E ≤ n, n + 7E ≤ 6C | (2/5, 1/5), (2/3, 1/3), (5/9, 1/3) |
| 4 or 5 | C ≤ 2E, 3E ≤ n, n + 11E ≤ 8C | (2/5, 1/5), (2/3, 1/3), (7/12, 1/3) |

At E's top rate, keeping four possibilities costs C an extra match
every 36 symbols in the limit. One actual execution still takes
just one path. The lower bound is on its average over alternative
starts, hence also on the worst case. Merging alternatives can
remove the restriction. The inequalities are not per-step rules.

### Why there is a change at four

The [first proof](../../Pinwheel/Collective/Rates.lean) prices each of
36 states by an integer. For each symbol the violation of a proposed
inequality is at most the increase in price. For example the third
price pays 1+7δE−6δC on a single step. Add the bounds. All prices
cancel on returning to the original set, even if permuted.

To prove the stronger inequality, follow the whole *unordered set*
of possible states. If two ever coincide, no suffix can separate
them. Remove those edges. Now the third price can pay
k+11ΣδE−8ΣδC on each surviving step. This fails in the graph
of individual states. A counterexample is the nine-symbol loop below.

[RateAtlas](../../Pinwheel/Collective/RateAtlas.lean) generates the
sets and relaxes the integer inequalities. The
[kernel check](../../PinwheelWitness/Rates.lean) needs no trust in
the search. It verifies each initial set, both symbols on each of
476 four-state rows and 185 five-state rows, and the prices and
successor images whenever distinct. Even a program leaving the
initial set with k distinct images has total excess at most 31.
Repeat a permutation 32 times. Its excess scales by 32 and is an
integer, so the original excess cannot be positive.

### Programs that pay these prices

[RateLoops](../../Pinwheel/Collective/RateLoops.lean) checks the following
entry, repeat and return words on the four-tick machine. Pay the entry
and return only once per row, however many repetitions. Each row
restores each starting state individually. The numbers shown are
*additional* per repetition, the same on every listed input.

| Input indices | Enter | Repeat | Return | (n,C,E) |
| --- | --- | --- | --- | --- |
| 0–4 | empty | `11111` | empty | (5,2,1) |
| 0–4 | `000000` | `000` | `11000000011111111` | (3,2,1) |
| 0–2 | `0110001000110` | `110110110` | `11111` | (9,5,3) |
| 0–4 | `0001000` | six copies of `1000` | `111100010001111` | (24,14,8) |

Choose repetition counts in proportion to the desired fractions of
time divided by the respective lengths. Their rounding error and
the single entry/return costs (41 or 45 symbols in total) vanish
as the time increases. For a different subset of size at most
three, first permute into 0–2 and undo the permutation at the end.
The [24-symbol library](collective-feedback.md#five-states-and-two-codebooks)
suffices. This proves sharpness in the unbounded recurrence.
Final readout, startup, finite credits and the 16-bit TX limit
remain separate.

### Programming length and both charges exactly

For integer n, C and E let the three slacks be n−3E,
8C−11E−n and 2E−C. Each of the three bodies for all five states
increases a different slack by exactly two, leaving the others
unchanged. The first two slacks have the same parity. We need four
ways to enter these loops if we want every parity choice.

[Rate.saturated](../../Pinwheel/Collective/RateInterior.lean)
gives a word for **every** triple with slacks at least **12, 22, 2**
respectively. It leaves every input in place and spends the requested
number of matches on *each* path. The four prefixes also equalize
the unequal charges of entering and leaving. Their costs including
all entries and returns are (84,46,24), (88,48,25), (99,55,29)
and (98,55,29). Select by the parity of n−3E and C. Subtract the
selected costs in slack coordinates and halve. Those are the
three loop counts. Parity supplies the extra unit where a base
has slack 13, 23 or 3.

For example (150,84,45) has slacks (15,27,6). Start from
(88,48,25) with slacks (13,21,2) and take 1, 3 and 2 repetitions.
The result lasts exactly 600 raw ticks. This fills the interior
with bounded margins. It leaves open precisely which points near
the boundary are feasible at a given finite length.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.RateInterior PinwheelWitness.Rates
```

## Which weights can a shared wire select?

A one-bit request from any number of parties has a special form.
Have each send a low word L for zero and a high word H for one.
They have equal length. Require L to have a one only where H does
too. Then the wire presents H exactly for unanimous one, and L in
every other case. Reversing the roles of L and H is not free for
more than one selector. Does this order constrain the programs,
even when both are reversible?

The local product searches `weight-pilot-18` through `-23` suggest
that increasing the symbols may increase C but can never increase
the sum of E over five possible starts if both commands permute
the panel. A single run can behave differently. Check this on the
full graph of *pairs* of possible panels. Look for the first failure
with fewer alternatives. If there is such an obstruction, is it the
only one? Try to realize arbitrary pairs of permutations, with every
signed difference of C and E allowed by the bound, including unit
differences. Keep absolute prices and finite-length costs separate.
A common transformation or a common charge before or after the
selection may help. Require constructive words for the generators
and a proof they suffice under concatenation.

For the next local mathematical checks use `21af34db` as baseline.
Hold the four-tick machine, input locations and two guard profiles
fixed. Examine programs before the drain, varying only the paired
words and the set of possible inputs. Use the [same search budget](#the-cost-of-retaining-alternatives)
with compact index graphs, one memory-intensive search at a time,
and small checked witnesses. Preserve counterexamples even if they
can be replaced by shorter ones. A second question is how the answer
changes when a command intentionally loses a distinction. No extra
simulator allocation here.

## Can the two-choice theorem fit a real transfer?

At `13bb5162` the [kernel result](../../PinwheelWitness/Choice.lean)
decides existence up to a common two-channel baseline, with unbounded
command lengths. The proof can spend many symbols treating states
separately. Try a different compiler for the same specification. Use
one conditional five-cycle, so a common price vector p just afterwards
contributes a difference p(next)−p(current). These differences sum to
zero. Can a single vector pay **every** zero-sum bill? Can we re-use
the same steering step in both the reversible and merging cases?

For a reversible target, get a representative from each cycle type
with zero total differences. Adjust the desired totals separately,
then equalize the actual prices on the lower word. For a merging
target, choose a merge that the final state map already makes and
compare common prices before and after it. Hold the guard timings,
three wires, starting panel and observation rule fixed. Count the
worst case for a binary price on each branch, measure typical examples
and ask whether different choices can share the same length and
prices. Compare with a direct use of the proof generators. Require
independent raw checks of the words and rejection of an impossible
request. A length below 65,535 is necessary, but any real session must
also fit the header, credits and readout. Stay within the local graph
and memory limits. No extra pins or simulator work for this step.

### Equalizing a whole alphabet

The first compiler at `40457122` uses one independent operation per
branch when either merges. This can make the price corrections larger
than the original words. The first trial took up to 10,111 symbols
on just thirteen examples. Check a uniform worst-case guarantee before
changing the construction. Incorporate the [slack padding](#programming-length-and-both-charges-exactly)
so a stateful program can concatenate commands without exposing their
duration or their base in the sum. First prove that any finite list
of admissible pairs can be given one price and length. Then try for
an explicit bound for binary prices using the executable compiler.

For shorter words, look for elementary mergers which have similar
or identical charges on both branches, then compose. Also try changing
the unweighted codebook and spreading the necessary correction evenly
among all missing states. Compare on the same panel, from every input,
with the same targets and clock. Measure symbol counts and common
padding separately. Use the graph budget above, bounded batches of
local calls, a deterministic sample and a few exact small searches.
Retain a direct control and recheck the words at raw resolution.

## Decision on the charge language

[One exact order restriction](collective-choice.md) remains when
both programs preserve the five states. Just one merge removes it.
Keep the common instruction budget and composition rule from
that study. The baseline compiler fits two arbitrary binary-price
selections. A direct implementation of the slot and run counter
should be much shorter. Test that before judging feedback by
its general compilation cost.

For mathematical context, [Ziemian's rotation sets for subshifts
of finite type](https://www.impan.pl/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/en/publishing-house/journals-and-series/fundamenta-mathematicae/all/146/2/108781/rotation-sets-for-subshifts-of-finite-type)
(1995) give a general polyhedral description for a transitive system
with an observable on adjacent symbols. Our calculation directly
uses the guard graphs with their multiplicities, exact integer
inequalities, returning to the represented phases and finite
padding costs. It needs no transitivity assumption.

## Reading the end of the stream

`burst-pilot-02` found 75 ordered nine-symbol choices with
independent window statistics, compared with none shorter in
a search from the 36 reachable symbol states. Each word had to
send both states to the bit it represents. Work from `205b12c3`
with the following pair. The initial four-symbol header ends in
phase 0, which represents 0. Represent 1 by the same state with
E only six clocks from eligibility instead of ten.

| Input | Word | Matches from 0 (C,E) | Matches from 1 (C,E) |
| --- | --- | --- | --- |
| 0 | `000001010` | 6,3 | 5,3 |
| 1 | `001101010` | 5,2 | 5,3 |

For k slots write N for common slots, R for runs, b for the last
joint bit and m=N+R. The first raw prediction in `burst-pilot-03`
missed a C match difference at the end of a run. With a trailing
zero, the one-slot input 1 gave delays (17,33), compared with
the predicted (11,33). C counts m instead of N. `-04` agrees
with this correction. More surprisingly `-05` suggests dropping
the zero encodes b too. Give the guards 3+6k and 3+3k logical
credits. After the data they should have 1+m−b and 1+R left.
Hold X low. Measure clocks to the two BUSY falls relative to
the first such raw sample. Predict

\[
  d_C = 5+6m-5b,\qquad
  d_E = 21+12R-5b+[N>R].
\]

The residue of C determines b. E's extra tick should test whether
there is a pair of consecutive common slots.

Try TX-only sources with the same eight-clock cadence. Resolve
the waveform and check both observed completions from new digital
sessions. Use the same [pin budget](#experiment), guard images
and pulse scheduler as the five-state tour. Change the boundary,
credit or release rule in controls and require a specified wrong
measurement. Check all start and end bits, all-zero, isolated,
adjacent and long runs, a refill boundary, and multiple parties.
Explore both the pulse recurrence and the Ready step relation.
Compare with the four-clock window chain. A successful read of
this example alone would leave readout of arbitrary independent
weights open.

### An address and two integers from just two edges

A stronger question is whether the ordinary low tail after a
program already reveals **the final state and both independent
reserves**, with no RX and no transmitted read operation. Use
the same two guard profiles, idle levels and readout. For each
of the five phases, vary both positive residual credits. Test
whether the ordered pair of completion delays distinguishes every
triple. Seek the shortest collision and the maximal subset of
phases that needs no remedy. If necessary search for a single
common suffix such that the five sets of possible times become
disjoint. Compare with actively encoding a state tag in the low
digits of accumulated charges, or a uniform reset when only
totals are required.

Start at `205b12c3` plus the calendar experiment. Work in the raw
recurrence first. Follow the [same limits](#experiment) for digital
checks. Use one finite graph or a small grid of counts at a time,
direct phase-by-phase simulations, closed-form predictions and a
proof if possible. Check the exact times of the last high, fetch
and idle using the original Ready engine. Include the close,
common header and guard credits in any length claim.

### Reading with uncertain clocks

The exact phase decoder at `5a044027` is for noiseless times.
A particular computation may leave gaps between its answers.
Does the calendar already correct an error of one whole guard
clock on each read? Treat the reference time as a third
measurement, potentially wrong independently. The state evolution
and clocks are unchanged. Check both the difference between
the two timestamps and the two differences from the reference.
Find a sharp indistinguishable pair, a decoder with cost independent
of bitmap length, and a proof or counterexample for arbitrary
length. Compare with the fully programmable panel. Consider
whether changing the code buys extra margin. Use the same
[limits](#experiment) and test observed errors by postprocessing
the retained outputs. Keep launch skew and changes to the path
delays separate.
