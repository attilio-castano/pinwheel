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
