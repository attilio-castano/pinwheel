# What can the union of private requests program?

## Experiment

A sender holds a subset of a finite set of requests. Everyone
uses the same encoding. We want the delivered **program** to
depend only on which requests appear anywhere, regardless of
order, grouping, overlaps, multiplicity or the number of senders.
No host gets the union before choosing what to transmit. The
[one-question construction](collective-choice.md) can select two
arbitrary transitions. Can we replace the two outcomes by
**a different operation for every set**?

At each tick, a sender lowers a wire iff some request in its set
belongs to a specified mask, with optional constant ticks. Thus
in pass polarity the combined word is a bitwise OR, a map that
preserves unions. Allow arbitrary masks. Emphasize the case
where each position uses a single request. Permit a receiver to
keep a hidden phase until the end of the whole program. Charge
program bits, clocks, matches, input preparation, startup,
number of devices, timing tolerances and readout. A large
lookup table can hide exponential work.

Compare the [unchanged crossed guards](collective-feedback.md)
and [the proposed single guard](collective-retry.md). An
algebraic construction for the latter cannot count as an
existing Pinwheel demonstration. Keep RTL and the entry untouched.
Start with ideal aligned raw ticks. Test a selected protocol on
the existing replay path if it fits the stated limits.

## Conjectures to challenge

1. Suppose every final action is a permutation. Does a common
   charge restrict the resulting group program? Check sign,
   thresholds and examples that vary a price. If the total of
   all possible starts is allowed to vary, is its monotonicity
   on comparable sets the only condition? Check joins of
   incomparable requests too.
2. Can a transition merge two states only if **every** request
   is represented? Explore a run of passing samples with a
   break anywhere. For the proposed retry, a whole turn of
   passes leaves the spare phase intact. Zeros can restore the
   represented panel early. Try separating these cases at the
   end, while preserving every distinction on proper subsets.
   Seek both an exact construction and a lower bound when prices
   are fixed. Compare against independently testing every input
   pattern by unanimity. That comparison requires different
   information at the senders.
3. Seek a small working demonstration of a distributed decision
   such as coverage, an exact set comparison, an exclusive
   assignment or committing a tentative update on full coverage.
   Report any intermediate values exposed to the participants.
   Show what changes when only one sender changes only one bit.
   Compare to deterministic serial broadcast under an explicit
   communication model, and to a conventional local decoder
   with the same bus access.

Start from `3a2c09ae` and use the [local limits](collective-protocols.md#initial-allocation).
Keep bounded searches to at most two million live states per
partition and record transient attempts in fresh directories
under `build/collective/`. Use Lean for the structural arguments
and independent raw checks for example programs. Start with
source-only trials. Before any new replay on the unchanged chip,
fix the expected traces, controls, comparison and resource budget
here. No layout or physical claims.

## A three-symbol block on the unchanged guards

An initial look at the 36-state transitions suggests a different
construction at `b53aa727`, without the proposed change. Work in
the [four-raw-tick feedback model](collective-feedback.md),
with the states numbered by [FeedbackIndex](../../Pinwheel/Collective/FeedbackIndex.lean).
Send 000 if the sender covers a request and 100 otherwise.
On a nonempty group the sampled data wire then has 000 for
presence in the union and 100 for absence. Test the five starts
8, 13, 20, 26 and 5. A miss seems to move 13 to 26 and 20 to 5
while preserving the rest. Both programs cost exactly (2,1) per
start. Repeating the operation would keep the first negative answer.

Use 13 and 20 for two possible prior states. The other two
positions 26 and 5 should record that a test failed. Find one
common word that folds the four outcomes back onto two and
simultaneously credits both match counters. Try any two maps,
conditional exchange and collapse, and especially counting both
fully covered groups and **runs** of fully covered groups. Include
8 for an optional third state. Check the shortest encodings by
an independent transition path. Seek lower bounds on the cost of
a persistent test, including words that do not end on the same
phase. Compare with running a distinct update per item and with
sampling a raw aggregate, including what information is returned.

Keep the same local limits. Enumerate transitions in memory with
the original raw rule and the indexed rule. Test composition,
zero or multiple misses, overlapping sets, credit errors,
prefix and terminal effects. Before a new pin replay record the
physical TX and timing contract and the budget here.

### Rate when placements may vary

Allow one query in any slot, interspersed with fixed zeros or
ones. A query sends zero if covered, one otherwise. Compare to
repeating a fixed block per query. Seek the highest asymptotic
query density compatible with retaining the two previous states
and both coverage outcomes as **four distinguishable phases**.
At a cut, keep both all-covered images and the sets of all
possible images with an earlier uncovered request. If any two
classes overlap, all subsequent slots can be chosen covered,
so fixed later programming can never separate them. Test a
one-state controller too. Prices and earlier observations are
excluded from this particular lower bound. If an unrestricted
graph would exceed the initial cap, keep a smaller quotient or
prove a bound with selected paths. Check separately whether a
candidate actually closes with suitable prices and phase.
Keep the four-tick symbol fixed for this comparison.

For the stronger contract require every future charge in the
two-state experiment to depend only on the prior state and the
Boolean answer. Then two paths in the same class that meet at a
phase must have identical accumulated prices. Test the necessary
condition modulo two on the first guard alone. If it strengthens
the density bound, seek a matching construction for both exact
prices. Leave the original phase-only test separate.

### Quantitative demonstration

At the two-state starts 13 and 20, a candidate common 18-symbol
word `011100010011101000` seems to return 20 on full coverage
and 13 otherwise. Check the individual prices, the initial
two symbols after launch and an optional fixed suffix. Seek
the number of complete groups, runs of such groups and whether
the last is complete, all in two BUSY falls measured from the
data end. Require individual timestamp errors of at most one
guard tick for a robust reading, including the reference itself.
This allows errors of at most two ticks in a difference.
Check whether the interval between the falls can give useful
information even without the reference. Count deadlines and
guard budgets and test wrong settings. Keep source timing exact,
vary only the readings for this test.

Compare all ordered pairs of three-symbol words with four
fixed boundary phases of the same type, with one price per
guard independent of every case within a test. Try every
choice of the two previous states, complementary rotations and
closures shorter than 18. A closure sends either prior state
to the all-covered state on success and the other state on a
miss. Require an invertible two-by-two price difference on
counts and runs for fixed final bit. For any shortest candidate,
also try folding the fixed end into the last closure. Compare
the best programs for total length, robustness, proof obligations
and physical timing, retaining the original direct design as
a control.

### Pin experiment

Use the [two feedback profiles](collective-feedback.md) at
strides 6 and 11, with the same active-low releases, one
source clock per source tick and one guard clock per two
source ticks. Use the unchanged TX-only driver from
[the earlier calendar](collective-readout.md). Every sender
transmits an initial 100 including launch. For each group
send a three-symbol test per request and `011100010011`.
Put `101000` between consecutive groups only. This combines
the end with the last transition. For G ≥ 1 groups and S
tests expect 3S+18G−3 TX symbols and guard budgets
(1+2S+11G, 1+S+6G). A fully covered group is one for which
each request is supplied by at least one sender.

Use eight shifts needing 3,5,4,6,3,7,4,5 skills. Split skills
among three people with some overlap. First expect 11000111
and hence (5 complete, 2 runs, final true), with delays (53,64).
Change only the last essential skill, then separately change the
placement of a gap without changing the count. Duplicate a row
and permute senders. Test all-covered and all-incomplete schedules,
an empty list of requirements, repeated gaps and partial last
chunks. Deliberately reduce C credit by one, and separately add
one to E, expecting valid but incorrect results (5,3,true) and
(4,4,true). Check each wire at each edge, every host response,
the exact exit times and all 27 independent one-tick timestamp
perturbations per session.

Budget at most 1,000,000 additional chip edges in each of
the source, RTL and existing functional gate models for the
union demonstrations, starting with a small source check.
Keep earlier [readout](collective-readout.md) tests in their
own allocation. Stop on any unexpected result, file mismatch
or resource pressure. Use the same runner, frozen hashes,
fresh attempts and four-process maximum. No modified-hardware
simulation.

## Costs of exporting a result

A receiver that distinguishes four outcomes might use several
phases for the same outcome. Contrast this with requiring one
fixed phase per outcome so that a subsequent operation can
start at a known position. Both require different outcomes to
be disjoint. A third variant permits multiple phases per answer
but requires one charge per answer. These are **three distinct**
uses of a bounded state. In particular, retaining a tag does
not imply being able to decode it from BUSY.

At `68436fe3`, follow up the first density probes with exact
finite bounds. Keep the same slot alphabet, all 36 possible
starting phases, any two different initial states, any fixed
padding before, between or after questions and no earlier
observations. Demand correctness for all independent choices
of the m questions. Require both guards still live, count
matches without termination and take the block length n
in symbols of four guard ticks. Check the following predictions.

| Allowed representation of (previous state, at least one miss) | Proposed necessary bound |
| --- | --- |
| Any disjoint sets of phases, m ≥ 5 | 3m ≤ 2n + 2 |
| Disjoint sets, but C parity fixed per outcome | 3m ≤ n + 7 |
| One phase per outcome, m ≥ 3 | 3m ≤ n |

Seek matching families for every large enough m. Check small
exceptions and both exact charges. Try to verify upper bounds
in Lean using short certificates. At a cut, one can throw away
all earlier misses and test the remaining suffix against two
clean starts. One may also normalize by exchanging start labels
and translating the C parity of each start separately. Check
each use of these rules. Source-only, with the same memory and
thread limits. Keep the program independent of measured results.

## Working coverage program

The [encoder](../../scripts/collective/coverage.py) implements the
short form above. The leading high is part of TX, outside the
program evaluated from `first`. C and E see four guard clocks
per TX symbol. The sender has eight clocks per symbol. After
the leading high, the two zeros reach 13 and cost one match
on each side. Write p for the preceding result and b for
whether every request of this group was supplied.

| Part | Initial phase | End phase | C, E matches |
| --- | --- | --- | --- |
| `000` | 13, 20, 26, 5 | unchanged | 2, 1 |
| `100` | 13, 20, 26, 5 | 26, 5, 26, 5 respectively | 2, 1 |
| `011100010011` | 13 or 20 | 1 | 8, 4 |
| same word | 26 or 5 | 0 | 6+p, 4 |
| `101000` between groups | 0 or 1 | 13 or 20 | 3, 1+b |

Each request has its own open-drain test. Several providers may
cover the same requirement. A single missing requirement changes
the phase and no subsequent answer in the group can undo that
change. The price of testing does not record where, how many
or whose. The shared data wire itself exposes the union.
Anyone observing individual drives could learn more.

Write G for the number of groups, S for their total size, N
for the number fully supplied, r for their runs and b for the
last result. Put u = G−N and h = r−b. The
[program proof](../../Pinwheel/Collective/CoverageCode.lean)
gives C and E charges of 2S+9G−2+2N+h and S+5G+N−b.
This leaves 3+2u−h and 1+u+b respectively. TX fits exactly
when S+6G ≤ 21,846, and that condition also suffices for both
credits. A single group can contain 21,840 requests.
[CoverageWire](../../Pinwheel/Collective/CoverageWire.lean)
proves union for independent senders by composition under
concatenation. The empty group succeeds vacuously.

Let O be the end of data. In guard ticks the delays from O are

```text
X = 17 + 12u − 6h + 6b
Y = 22 + 12u − floor(h/2) + 6b
```

[CoverageClock](../../Pinwheel/Collective/CoverageClock.lean)
derives these two BUSY falls, C before E, by applying the
[drain curves](collective-readout.md) to the paired Ready clocks.
Both must be armed, use the stated credits, deliver every symbol
as scheduled and continue in the specified idle condition.
`PinwheelWitness.Drain.correct` supplies the finite curve check.
The deadline 22+12G is attained when every group fails, possible
if each has at least one requirement.

With readings o, x, y each wrong by at most one, compute

```text
h = floor((2(y−x−5)+4)/11)
j = floor((x−o−17+6h+2)/6)
u = floor(j/2)
b = j mod 2
r = h+b
```

Even without o the first line counts runs that ended with a
gap. The exact difference is 5 + ceil(11h/2). Check that
the counts are attainable for G bits and that o, x−X and y−Y
have range at most two. The [inverse](../../Pinwheel/Collective/CoverageNoise.lean)
proves necessity and sufficiency of one common origin for some
bitmap. A particular roster may preclude some bitmaps. With
two ticks of error the same report (1,34,46) can come from
1100 at origin 0 or 1010 at origin 3. The guarantee concerns
timestamp readings. It allows no skew in the underlying tests.
Even exact readings can silently decode a wrong credit setting.

## Repeating the pin comparisons

At `919a6556` add five explicit suites to the integrated runner.
Keep the default and large groups unchanged. Start with

```sh
python3.12 -B scripts/check-collective.py --source-only --tag NEW_TAG \
  --suite calendars --suite calendar_controls --suite aliases \
  --suite coverage --suite coverage_controls
```

Compare every source identity with `burst-source-03`,
`burst-source-02` for aliases and `union-source-01`. Only
then use a fresh tag without `--source-only` for RTL, adding
the usual verified `--netlist` and `--models` for the gate
comparison. Expect 247,402 previous and 146,614 new chip edges
in each model. This stays within the existing readout and
coverage allocations. Compare complete receipts between RTL
and functional gates, stopping on any discrepancy.

## Removing the independent-slot assumption

Can an overlapping mask or a second occurrence of a request beat
the rate bounds? Keep per-slot pulses, no earlier readout and
all subsets of the public requests possible. Allow any fixed
bit or any query that asks if a nonempty mask intersects the
union. Compare all-covered against missing a single item. Only
singleton masks on that item can differ. In particular each
item must occur at least once as a singleton. Study the resulting
weaker necessary conditions first. At a question, all earlier
one-miss paths take the covered branch. Only a clean path can
fork. A bound proved here for singleton tests used once will
survive arbitrary extra nonsingleton questions by treating them
as fixed zeros.

For repeated singleton masks, count the number of separate
occurrences and the number of distinct questions. Check whether
a nearby use of a repeated question can restore an otherwise
lost distinction. Test both price and phase constraints. Keep
the search and proof limits above. Treat a search for this new
case separately from the earlier three claims.

For serial comparison, complement each provider's input row.
All-covered is exactly the [disjointness
test](../../Pinwheel/Collective/Duration.lean) on those rows.
Apply its existing arbitrary-protocol lower bound in two settings.
First let all owners learn the result. Then consider only a
passive reader with no private input, which can hear the public
transcript. Compare against direct OR with a local counter too.
Charge private preparation, public launch and cold time separately.

## Three suppliers, eight shifts

The [pin program](../../scripts/collective/coverage_pins.py)
uses 252 symbols per supplier. C and E use 163 and 86 initial
credits. Each supplier has one stream and halt, each guard
one wait, one stream and halt. The first example pays (155,81).
The end of the data is guard tick 1,177 after installation.
The 39 commands across five ports finish after 5,044 fast ticks,
including the longest installation of 1,962 ticks.

| Change | Coverage | BUSY falls | Decoded complete, runs, last |
| --- | --- | --- | --- |
| Start | 11000111 | 1230, 1241 | 5, 2, yes |
| Remove the last essential skill | 11000110 | 1230, 1246 | 4, 2, no |
| Split the first run | 10100111 | 1224, 1240 | 5, 3, yes |
| Reverse order and duplicate the first supplier | 11000111 | 1230, 1241 | 5, 2, yes |
| One less credit on C | 11000111 | 1224, 1240 | 5, 3, yes **wrong** |
| One more credit on E | 11000111 | 1230, 1252 | 4, 4, yes **wrong** |

The last two cases pass the ordinary transport checks. The
first wrong pair is even identical to a different correct pair.
[The receipts](journal.md#timestamps-at-the-public-pins-december-30)
cover the simultaneous Lean source, unchanged RTL and functional
gates on the existing netlist. They include all-complete,
all-incomplete, empty-group and gap examples and all 27 timestamp
perturbations of each observed triple. These are digital traces,
with independent cold uploads before connecting the chips.

## Why this word

Run `cd scripts && python3.12 -B -m collective.coverage_fold`.
[The search](../../scripts/collective/coverage_fold.py) enumerates
all ordered bitwise choices of up to three symbols with two
start labels, a sticky failure on each, and a single price for
all four states and both choices. Only `000` and `100` work.
There are four orientations. For each, search for a common
word sending both successes to the next true start, and both
failures to the next false start.

Remove the cost on the fourth path from every path separately
for C and E. This loses no distinction required by the objective.
If a guard pays a, b, c, d for success after 0, success after 1,
failure after 0 and failure after 1 respectively, the coefficients
on N, r and the final bit are b−c, a−b+d−c and c−d, on top of
c per group. Keep a nonzero determinant on N and r for a fixed
final bit. Merge only states with identical remaining prospects
or discard those with an irreversible wrong collision. The largest
layer had 5,224 triples of positions and price differences.

| Success phases, failure phases | First possible close through length 18 |
| --- | --- |
| 13,20 and 26,5 | `011100010011101000`, determinant −1 |
| 13,28 and 26,5 | none |
| 20,13 and 5,26 | `011101100111101000`, determinant −1 |
| 28,13 and 5,26 | none |

The final six symbols of the chosen close prepare the next
group. Omit them on the last group and read the new phase
directly. This finite search proves no claim of shortest total
TX including first and last groups, other pulse shapes, variable
cost tests or different readout schemes.

[The price of a reversible union](collective-colors.md)
returns to the first conjecture about the proposed
retry rule. It also considers the role of overlapping
request masks.

[Five states under a union](collective-five.md) asks
whether all five alternatives can survive a coverage
test that changes their aggregate E charge. This uses
the existing guards.
