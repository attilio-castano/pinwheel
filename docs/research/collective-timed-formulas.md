# How much logic fits in one arrival time?

Opened at `763b3064`. The [return calculation](collective-hall.md)
suggests a language with just one dynamic value. A stage
waits until it has an incoming release and nobody is
blocking the line. Its own release stays high. The next
stage can start without a host ever reading the value.

## Model and comparisons

Consider a positive Boolean AND/OR formula, each input at
one leaf. All leaves are essential and independently
chosen. Permit exactly one optional half-open blocking
interval per input, active when the bit is one. Assign
each interval to a stage. A stage takes a date s, closes
the union of its active intervals, and returns the first
unblocked date ≥ s. The output starts at 0. Accept when it
reaches K. All intervals have integer endpoints in [0,K].
The chronology, grouping and endpoints are public. No other
information passes between stages. Model constants and
repeated inputs separately.

Charge two resources:

* K transitions, i.e. K+1 distinct dates including zero.
* B sequential waiting guards, with arbitrary fan-in on
  a passive net. Count transmitters, strobes, connections,
  loading and command costs separately.

Try to minimize both simultaneously. Compare the result
to a naive serial evaluation, one passive union encoding
a CNF, and a direct Boolean circuit. The
[earlier closure price](collective-closures.md#exact-price-of-the-pair-trigger)
has a different contract, including preserving all the
original data bits. The [formula communication bounds](collective-formulas.md)
charge serialized communication without free timing.
Neither gives a lower bound here.

## A proposed exact compiler

Normalize by flattening adjacent gates of the same kind.
Try the following costs on a tree of essential leaves.

1. K is one plus the number of binary ANDs. At a leaf use
   one slot. At AND use the sum of child spans. At OR
   share both endpoints and separate the internal dates
   in child order.
2. One stage for a leaf. At AND fuse adjacent boundary
   stages. At OR put non-leaf children in disjoint blocks
   in series. Single leaves can bypass them in parallel.
   Thus B = 1 + Σ(Bᵢ−1) at AND, B = max(1, Σ Bᵢ over
   non-leaf children) at OR.
3. Test correctness both from zero and under substitution
   into larger programs with shifted and stretched dates.
   Check the resource recurrences against actually emitted
   intervals, not just expression counts. Try to find
   small cases where a different order or a non-tree
   implementation beats either number.

For a lower bound, follow the necessary jumps of a minimal
accepting assignment. Every true input must make progress.
At an OR, can two different children have the same internal
date or an essential internal jump in the same stage? Try
splicing a proper prefix of one minterm and a proper suffix
of another. At AND every pair of leaves in different children
can occur together. To price stages, inspect the possible
residual functions of a suffix. They must form a chain
across any fixed stage boundary. Can two independent AND
factors both distinguish multiple nonzero residuals across
the same boundary?

## Device target

One unguarded two-word image per leaf, controlling only
the time of one START. A false interval can be placed
before the event instead of removed. Keep *all* instruction,
command and response bytes identical while changing inputs.
Seek four clocks per date and five per stage with a one-tick
path budget. In particular try trigger at t or t+1, final
release at t+4 or t+5, visible to the next guard by t+6.
Check the previous aperture at t+1 through t+3 and the
initial low drive. Try to break the margins with an isolated
fault. Compare simultaneous source traces to predictions
using only local command scripts and the passive wiring.

## Limits

Use deterministic finite searches, up to two million live
states per partition, at most 150,000 pulse simulations and
five million chip edges for source runs including failures.
One search or simulation at a time, single-threaded proof
development. Use the existing runners, fresh names in
`build/collective/` and at most four replay workers. Decide
on RTL and functional cell evidence after the source runs.
Preserve negative cases and all earlier attempts. No change
to guard-03, no external actions, no physical claims.

## Two extensions to test

At `63b70d07`, before generating schedules, try two harder
outputs with the same budgets.

* Return the **first** true rule in a priority list of
  independent formulas, or none, from the last date alone.
  Can we reserve one distinct successful date per rule,
  with no additional waiting stages? As a control, allow
  the opposite polarity. Earliest agreement of two sets
  is easy if a false bit blocks its own date. Look for
  nested formulas where both direct passive encodings are
  costly. Report both alternatives.
* A graph on the inputs specifies which pairs suffice.
  Find the exact class when each sender can block one
  interval. Conjecture a connection with intersections of
  two Ferrers relations. See [Sen, Das, Roy and West,
  Theorem 5](https://www.dwest.web.illinois.edu/pubs/intdig.pdf#page=12).
  Try to discover when one can exchange guards for dates.

One more timing target is to price a **local** interface
that guarantees the same one-tick uncertainty at each
handoff. Count the first and last tick seen by a receiver
under independent delays. Compare the proposed four ticks
per date and five per stage with the optimum under that
interface. This would be a bound for a particular contract,
not for every use of the device.

## The five-clock handoff

Let t be the first date of one receiver. Its strobe is
a [one-low, two-high stream](../../Pinwheel/Collective/TimedPhase.lean).
The repeating word includes an extra low tick. Drive
from t−2. At each date t+4j the two high ticks and a
possible one-tick delay give **one guaranteed opportunity**
at offset 1 and three possible opportunities, offsets 0
to 2. The last tick of each four is always closed.
A later receiver can share the strobe if its t differs
by a multiple of four.

An active sender vetoes [a,b) by sinking from t+4a−2
through t+4b−2, inclusive. The extra low tick matters.
Even at b−1 the last possible poll sees low. At b the
core poll sees high. An inactive sender makes exactly the
same transmission earlier, finishing at least two ticks
before t. This is a timing input, with its own host service
and wire. It costs no varying packet bits.

A [guard](../../Pinwheel/Collective/TimedWindow.lean)
starts at t−6, drives low from t+1, and waits for both
a free line and the strobe. Suppose the first available
date is j. With δ equal to zero or one it triggers at
t+4j+δ, releases the line and gives its BUSY fall at
t+4j+4+δ. Its [pulse and the following idle](../../Pinwheel/Collective/TimedEdge.lean)
are both open. Tapping the release lets another stage
use it without reading or decoding that date.

For a period P and a stage offset S, require every
possible delay and poll offset to reproduce the same
aperture at the next stage. The latest release at 4+1+1
must reach its core at S+1. At the preceding date, its
last possible poll at S+2 must miss an earliest release
at P+4. Thus

    5 ≤ S ≤ P+1.

[frontier](../../Pinwheel/Collective/TimedHandoff.lean)
proves necessity and sufficiency for that step signal.
At P=4, S=5 the actual guard recreates the input for any
sequence of choices of the current or previous tick. Only
the strobe and this regeneration model have been priced.

[operate](../../Pinwheel/Collective/TimedGate.lean) gives
the first-free rule on a passive net. [Linked.observe](../../Pinwheel/Collective/TimedPlan.lean)
does the induction for any nonempty chain. With B guards
the last edge is at

    t + 5(B−1) + 4j + 4 + δ.

The proof assumes the indicated raw pin contacts,
launches, signal windows and final-command conditions.
It handles delays varying even between ticks. It does
not include rise times, fanout, unsynchronized clocks
or a proof of host software.

## The compiler

[Formula.emit](../../Pinwheel/Collective/TimedFormula.lean)
takes a formula and three dates. In a subprogram these are

* lo, the earliest possible entry and leftmost veto start,
* base, the latest possible entry,
* hi, the certificate of success.

Write w for the number of binary AND nodes. For any
lo ≤ base and base+w < hi, the [contract](../../Pinwheel/Collective/TimedContract.lean)
accepts *every* entry in [lo,base]. On success the reply
is hi. On failure the reply is at most base+w. All
intervals lie in [lo,hi). Entries below lo or at least hi
pass through unchanged. This last condition is essential
when joining components.

**AND.** Reserve the date base+w(left)+1 for the first
success. Start the second program there. Failure of the
first never enters the second. On success the first has
no veto left, even if the second moves further. Therefore
the last guard of the first and first guard of the second
[can be fused](../../Pinwheel/Collective/TimedProduct.lean).

**OR.** Both programs span [lo,hi). Give the second an
entry allowance of base+w(left). A success of the first
skips every interval of the second. A failure lies within
its entry allowance. When one program has no AND it is
either completely open or takes the date directly to hi.
In both cases we can [share a guard](../../Pinwheel/Collective/TimedShortcut.lean).
A shared group may otherwise change the answer because it
can activate an earlier sender a second time. The proof
of [Runs.splice](../../Pinwheel/Collective/TimedSplice.lean)
checks the required condition.

The top-level call uses (0,0,w+1). Formula.cost gives both
the number of guards (depth+1) and the original list of
leaf owners, including multiplicity and order, directly
from the emitted plan. The proof permits repeated labels
at the cost of repeated senders. None of these placements
depend on valuation. [Formula.execute](../../Pinwheel/Collective/TimedExecute.lean)
takes a linked implementation of **this emitted plan**,
and proves a unique date recoverable from the last guard's
edge, reaching w+1 iff the formula is true.

### Why identifying the winner needs separate analysis

Try the two rules A∧B, then C. A single guard with A on
[0,1), B on [1,3), C on [0,2) finds whether any rule
succeeds (decode ≥ 2). But B and C without A produce the
same 3 as a true first rule. C reopens a path to B.
The priority variant needs to account for this interaction.
Test a stronger price of one additional guard for a final
rule consisting entirely of shortcuts.

## One date for a priority decision

Give r independent positive formulas in descending priority,
using disjoint variables. The output is the **first** true
formula, or none. Allow *any* fixed decoder of the last
date. Start at 0. Each independent true bit activates one
interval on one stage. False means omission. No other test
or local memory. Let W be the total binary AND count,
and Bᵢ the guard price of formula i above.

Then the simultaneous optima are

    K = W + r
    B = sum of Bᵢ for rules containing an AND
        + 1 if the final rule contains no AND.

For r = 1 this includes the ordinary Boolean problem.
The final shortcut charge is real. Moving it to the
previous guard caused the A∧B versus C ambiguity.

[Menu.emit](../../Pinwheel/Collective/TimedMenu.lean)
gives each formula the same low endpoint 0, increasing base
by its internal width each time. Successful dates, from
highest priority down, are W+r, W+r−1, …, W+1. A success
is beyond every later veto. A failure fits within the next
allowance. Use disjoint blocks for rules containing an AND.
All intervening simple OR rules can share the **first**
guard of the next such block. A win there is at least
as late as every lower-priority date, and losing shortcuts
contribute nothing. A trailing run of simple OR rules
shares one guard. The [proof](../../Pinwheel/Collective/TimedWinner.lean)
allows repeated labels for this construction. The same
aperture result [gives the score](../../Pinwheel/Collective/TimedReader.lean)
by subtracting W with saturation at zero.

### Decoder freedom

[There is a canonical chain of inputs](../../Pinwheel/Collective/TimedSection.lean).
For date j, turn on precisely the intervals ending by j.
The reply is the largest reachable date ≤ j. To see this,
start with any run reaching i ≤ j. Removing all active
intervals ending later than i leaves the answer unchanged.
If one of them were needed at a stage, it would also block
the date at which that stage actually finished. Add every
other interval ending by j. Insertion can only increase
the date. Nobody can block j, so it never goes above j.
This proves both claims, including idempotence on the
reachable dates.

Consequently **every decoder computing a monotone
quantity must be monotone on reachable dates**. Just
evaluate it on those nested inputs. It suffices that all
occurrences of the same input end together to get this
conclusion. The one-interval lower bounds below need a
single occurrence. In particular the score, assigning
zero to failure and r to the highest priority, is
monotone. It really does put every success date above
every failure date, even if a lookup table is allowed.

### Why fewer dates cannot work

The following are mathematical lower bounds. The Lean
results above prove the upper bounds and the decoder
lemma. For terminology compare the minterms of
[read-once formulas](https://www.math.ias.edu/~avi/PUBLICATIONS/MYPAPERS/KLNSW93/paper.pdf#page=1).

Take the OR of the rules and flatten adjacent like gates.
A minterm is an inclusion-minimal set of true inputs
making this tree true. At AND it uses a minterm in every
child, at OR one in just one child. Every leaf occurs in
a minterm. Any minterm of a subtree can be extended with
a **fixed** set of outside leaves. Choose one minterm
in every sibling at an ancestor AND, nothing at ancestor
ORs. Under that exterior the whole success bit is the
subtree's bit.

Follow an accepting run on a minterm. At each stage,
while blocked, jump to the end of any interval blocking
the current date. This cannot jump over the first free
date. It gives a path of strictly increasing dates, with
nondecreasing stage numbers. Every enabled leaf must be
used. Otherwise the same jumps are possible without it,
contradicting minimality. In particular, two leaves that
can occur together have different right endpoints. A
partial sequence of jumps also certifies a lower bound
on the final date. Extra delays cannot prevent the path
from reaching at least its last date. This remains true
when two jumps share a stage.

In a subtree call a date internal if it ends a leaf which
is followed by a later leaf of the **same subtree** in
some minterm. Its largest leaf endpoint is never internal.
We count distinct internal dates by induction.

1. At AND all child endpoint sets are disjoint, since all
   cross pairs can occur together. Take a minterm in each
   child using a leaf of maximal endpoint. All but one of
   these maxima are now internal. A node with h children
   contributes at least h−1 new dates.
2. At OR, internal dates of distinct children are disjoint.
   Otherwise pick two minterms with the same outside
   leaves as above. At the common date, take the path
   through the earlier of the two stages, then resume
   the other path **after** that date. This uses a proper
   child prefix and a proper child suffix, hence no
   successful child. Yet it reaches at least the other
   minterm's success date, contradicting decoder order.

This gives W internal dates at the root. Each is positive
and a failure date. Take just its proper jump prefix. No
enabled interval ends any later, so the reply is exactly
that date. Add r distinct dates for the r possible
successes and also the idle 0. Thus K ≥ W+r.

### Why fewer guards cannot work

A stage boundary partitions the inputs into earlier and
later variables. With an earlier assignment fixed, look
at the residual Boolean function of the later variables.
For the whole success bit these functions form a chain
under pointwise implication. Only the date crosses the
boundary and the suffix acts monotonically on it. Decoder
order applies. This argument also holds after restricting
the outside variables of any subtree.

Call a boundary **live** for a subtree if it admits two
distinct residuals neither identically zero. It must be
strictly inside the subtree's stage range. A live boundary
of a child is live in its parent. Set the other children
to their neutral values.

* At AND, no boundary can be live in two children. Choose
  a smaller and larger nonzero residual of each. Combine
  the larger of one with the smaller of the other, then
  reverse the choices. The two products are incomparable.
  For each direction, make the larger factor true and its
  smaller alternative false, with the other smaller factor
  true. Disjoint variables make that possible.
* At OR, consider the children rooted at AND. Their
  **closed stage ranges are pairwise disjoint**. Indeed
  at any stage in a child's range we can cut a minterm
  path into a proper child prefix and proper child suffix,
  with prefix stages at most that stage and suffix stages
  at least that stage. If the stage contains a child
  variable, choose a minterm containing it and cut just
  before or after it. Every such minterm has at least two
  child leaves. If the stage lies in a gap, choose a
  leaf on each side in different AND factors. Such a pair
  exists since otherwise all factors but one would be
  empty. Extend using the same fixed exterior.
  At a shared stage compare the two prefix dates, including
  intervening outside jumps. The larger prefix can continue
  the other suffix. The resulting false success is exactly
  the contradiction at OR above.
* Thus the live boundaries within those child ranges
  are disjoint. Between successive ranges there is at
  least one **additional** live boundary. One can complete
  the earlier child or leave it false, with the later
  child still available. Fix any other children low to
  see the two distinct nonzero residuals.

Induction gives at least B−1 live boundaries for the
ordinary Boolean price. For several rules take their OR.
Every rule containing an AND contributes its whole price
as a separate summand, by flattening any root OR. If all
rules are simple, one guard is necessary. Otherwise it
remains to prove the extra guard for a simple final rule.

Take a leaf x of that last rule. Alone it wins, so it
starts at zero. Take a minterm of any earlier AND-rooted
alternative. Its proper prefix before the last jump
ends strictly before x's endpoint by decoder order. If
x's stage were at or before that last jump, just x and
the last leaf could reach at least the higher-priority
winning date. They cannot win that rule. So x is strictly
after the last jump of each such minterm, hence after
**every** nontrivial alternative. This costs one further
guard beyond their disjoint ranges.

These arguments price positive, independent, single-use
intervals, with one final observation. Neither letting
absence activate a veto nor observing several different
guards is covered by the lower bounds.

## Checking the price against arbitrary decoders

At `81fae7c2`, test all positive, read-once binary trees
and priority lists through five leaves. Try all orders
of the labels. Compute truth tables without executing any
intervals. Attempt to beat either predicted number using
all circuits after the following two reductions.

1. Remove unused stages. Only 0 and right endpoints can
   occur as dates. Replace those dates by ranks, rounding
   a left endpoint up to the next such date. At any jump,
   a current date is covered by exactly the same intervals.
   Therefore neither resource need exceed the leaf count.
2. Order the leaves by their intervals within stage, then
   by stage order. This changes only names, and all target
   labellings are tested.

For every such circuit, group assignments that result in
equal dates. Test which targets are constant on **every**
group, by intersections of bit sets of matching target
indices. This permits arbitrary decoding and does not
use the canonical-chain lemma. Compare with the stated
lower bounds. Separately test the compiler for every tree
and rule split in the original leaf order. Renaming does
not change the compiler. Use the initial study budgets.

### Pin targets

Use a two-rule control (A∧B)∨(C∧D) and a priority
version with A∧B before C. For the former, enable A and
D. Pick the first strobe late and the second early. Move
one release path from one tick to two. Predict a false
success on the last guard as a result of missing the
intended second sample.

For a larger example take independent plans in priority
order. Each wants every role filled and each role has
several eligible volunteers. Compile before knowing who
volunteers. Choose a pair of assignments where one person
moving one START time changes the winner from last to
first, with every command, program and response byte fixed.
Try cases with different priority winners at eight plans
of four roles with four volunteers each, or larger. Measure
all costs on simultaneous sessions. Compare first with the
one-guard alternatives allowing both global polarities,
then with unpriced parallel and priced serial alternatives.
Hold common wires, phase and deadlines fixed across each
pair. An isolated two-tick control may violate the prediction
of the one-tick contract. Keep the original five-million
source allocation.

For a matched comparison with the specialized [team
protocol](collective-teams.md), use p=10, q=24, r=2
at scale. This moves one sender in role 23 of the first
plan by 960 ticks. Do not expand the (very large)
direct CNF in the search. Count by the formula recurrence.

## Exhaustive price check

The [compiler](../../scripts/collective/timed_formulas.py)
and [independent layout search](../../scripts/collective/timed_search.py)
passed. Counts include ordered priority lists. “Labelled”
includes repetitions of the same answer table. A match is
a layout and a distinct target table it can decode.
Every layout is tested against *all* target tables of
its arity, including all permutations. There was no
violation of either lower bound.

| Inputs | Labelled | Tables | Compilations before relabelling | Layouts | Layouts with a decoder | Matches |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 | 1 |
| 2 | 6 | 4 | 3 | 8 | 7 | 10 |
| 3 | 78 | 26 | 13 | 127 | 75 | 146 |
| 4 | 1,608 | 236 | 67 | 3,539 | 1,157 | 2,822 |
| 5 | 45,720 | 2,752 | 381 | 154,213 | 24,061 | 67,558 |

Run `PYTHONPATH=scripts python3.12 -B -m collective.timed_search`
and `python3.12 -B -m unittest test.test_collective_timed`.
The tests also compare the [pulse traces](../../scripts/collective/timed_pins.py)
of all 1,190 assignments to the ordered compilations
through four leaves with the rule semantics.

### One changed START

The simultaneous source model gave the following results.
Times are ticks from cold reset, except the START offsets
which are relative to the end of installation at tick 736.
The 8-plan pair has a mixture of zero and one tick lags.
In the 10-plan pair every tap has lag one. A plan's
priority score counts down from the number of plans.
Both runs start with only the last plan complete.
Joining the last role in the first plan wins immediately
in the logical ordering. The larger **date** representing
that victory takes slightly longer to reach.

| | 8 × 4 × 4 | 10 × 24 × 2 |
|---|---:|---:|
| Senders, guards, shared strobes | 128, 8, 4 | 480, 10, 4 |
| Chips, passive nets, directed taps | 140, 12, 143 | 494, 14, 499 |
| Decisions, internal dates W | 8, 24 | 10, 230 |
| First possible date at guard 0 | 992 | 1,824 |
| Guard index of final result | 7 | 9 |
| First run, final date and BUSY fall | 25, 1,131 | 231, 2,798 |
| Second run, final date and BUSY fall | 32, 1,159 | 240, 2,834 |
| START chip, original and new offsets | 20, 46, 174 | 56, 126, 1,086 |
| Cold finish, fixed for the pair | 1,555 | 3,229 |
| Commands including installation | 700 | 2,470 |
| Runtime replies | 280 | 988 |
| Aggregate host transaction clocks | 171,500 | 605,150 |

Every input-independent byte really does stay the same.
The checker compares every installation image, host frame,
reply and service deadline within each pair. There is no
TX or RX data. Every chip needs its own phase-controlled
host in these runs. A processor already holding the bits
can evaluate the expression by a short scan. The point
is what the distributed participants can achieve by
sending independent pulses without anyone collecting
that array. See the [other protocol](collective-teams.md)
for the cost of avoiding count and phase state at the
receiver, and a different use of repeated matches.

In the `timed-edge` control the first guard reports date
1 and the second date 1. Changing only the handoff lag
to two in `timed-beyond` makes the second report 3. The
earlier guard's release missed the aperture and the
last leaf could now carry the time to a false victory.
All command replies still matched. Timing becomes part
of correctness even when the final byte stream looks fine.

### Replay decision

All 34 cases met their positive or negative prediction.
Use a fresh [runner tag](collective-protocols.md#replay)
and the four suites below. Budget 4.35 million edges each
on RTL and guard-03 functional cells, one study at a time,
at most four simulators. Compare the complete JSON and all
source fields except mode and partitioning.

```text
--suite timed_margin --suite timed_small --suite timed_plans --suite timed_scale
```

### Digital replay

At `5b6a1026` all four suites passed. The 34 cases
include 4,340,340 chip edges per model. RTL and
functional cell reports were byte identical. All
fields of the earlier source runs matched except
mode and partitioning. This includes the deliberately
wrong result one tick beyond the handoff margin.
The [journal](journal.md#timed-programs-through-functional-cells-december-31)
records the two digests. This checks digital behavior
of the unchanged design at the chosen input edges.
A board, skew distribution and clock rate remain
unmeasured.
