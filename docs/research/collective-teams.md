# Count complete teams with a blind interval

The [priority compiler](collective-timed-formulas.md) at
`81fae7c2` suggests a more demanding test. Make one plan
per team, one role per requirement and one independent
participant bit per volunteer. A plan works if **every**
role has at least one volunteer. A participant knows one
bit, one plan and one role. No messages from a coordinator
during the run. Keep START contents fixed. Let just the
launch date depend on the local bit.

## What should the interaction do?

Count *plans* that work, name the first such plan and
make all plan results available without computing the
list of missing roles. Compare the arbitrary formula
compiler with a specialized protocol that uses the
count and the time during which an engine cannot poll.
The response to the first missing role should suppress
every subsequent miss in that plan. One credit should
pay for an entire failed plan. With many simultaneous
volunteers, one time slot should cover their entire role.

Take p plans of q roles, r volunteers per role. Try
(10,24,2) for the large test and retain (8,4,4) for
comparison with the compiler. Include fewer than two
volunteers in small controls. Count all hosts, passive
nets, taps, launch times, clocks including service, and
which measurements are available to whom. A wide net
has a physical cost outside these digital models.

## Predicted timing

Let u=3q, R=u+4 and G=2u+2. The first slot of plan i
is at T+iG. Measure t from its start.

1. For role j, active volunteers sink a common line on
   [3j−1,3j+2] inclusive. Inactive ones make the same
   four-tick pulse before the entire run. With zero to
   one tick of delay a filled role covers 3j to 3j+2.
   An empty role leaves 3j+1 open even with both neighbors.
2. A second line opens at t=0, closes at u−1, with the
   same delay budget. A detector F waits for both high.
   Its stream has low length u+1, high length 1, and
   p+1 credits. The delay to another poll should be R.
   Thus F hits exactly once in [0,u−2] on a failed plan
   and not at all on a successful one. The last possible
   hit plus R is G.
3. The low pulse from an ordinary hit should cover all
   of u+3 through u+5 even at the two extreme hit times.
   A second detector at these dates, on its own slow
   strobe, should trigger on the first successful plan.
   With none, the first tail pulse of F is terminal and
   leaves that detector free to trigger at the next
   checkpoint as a sentinel.
4. At E=T+pG, open all inputs to F. Use one additional
   period on the plan mask. Its trailing low tick must
   pass before F is ready again. Predict the public BUSY
   fall at E+4+R times the number of successes, or one
   tick later. Can we get a full answer from F alone
   with one more ordinary listener reading its pulses?

Try vertices of the timing budget, alternating and
independent lags, one changed launch among hundreds,
and an isolated path pushed to two ticks. Keep any
failed predictions. Check each output event and
delayed drive against independent tests and complete
simultaneous source runs. Explore embeddings into the
shared Ready program semantics with explicit hypotheses.

## A demanding comparison

Let a passive listener sample **any** list of conjunctions
of signed private bits. One participant can drive at
an arbitrary subset of times under either local value.
The answer can depend arbitrarily on the first match.
This is a [decision list](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.70/LIPIcs.ITCS.2021.70.pdf#page=2).
Also try both physical input tests in either polarity.
Ask only whether **any** plan works. Can even this
one-bit question force exponentially more observations
as p and q grow together?

Try a random restriction. Keep exactly one randomly
chosen volunteer in each role, set all others low.
In each plan leave h uniformly chosen roles variable,
setting the other chosen participants high. Bound the
fraction of restrictions on which a given test can be
the first surviving, hence monochromatic, test. For
positive success, prescribed ones must include h roles
in a plan. For failure each plan must have a prescribed
zero among its live roles. With one inverted input
account for an extra disjunction. Predict at least
262,144 tests at (10,24,2) with h=6 even allowing this
extra freedom. Verify the counting and look for a
counterexample. No claim of priority for general
decision list complexity or lower bound on other
instruction sets, counters or networks.

## Budget

Follow [the existing study](collective-protocols.md#initial-allocation).
This separate comparison uses the same digital runners
and guard-03 baseline. No layout, candidate changes or
external actions. One search or simulation at a time,
up to two million live states per partition, single-thread
proof development, 150,000 additional pulse runs, six
million source edges for this specialized circuit including
pilots. Decide on RTL and functional cells after seeing
source results. No more than four simulator workers.
Retain all attempts under fresh `build/collective/` tags.
Use the existing five million source allocation for the
formula compiler, substituting the (10,24,2) pair for
a second (16,4,4) example if the estimates fit.

## The invariant

[Network.response](../../Pinwheel/Collective/TeamSelect.lean)
proves both answers for an arbitrary list of participants.
The only global choices are a role grid, a reference time,
plan count and two periods. Participation is local. The
proof allows duplicate offers for a role, absent roles
and different zero or one tick delays at every tick.
Decode the first index starting at 0. Use p for none.

* [Sends.drive](../../Pinwheel/Collective/TeamVote.lean)
  uses a one-low one-high stream with both levels driving
  low. The final tick remains low. [The shared input](../../Pinwheel/Collective/TeamLine.lean)
  is blocked across a filled role and open at the central
  sample of every missing one.
* [One generator](../../Pinwheel/Collective/TeamGate.lean)
  spends u+3 ticks low and u−1 ticks high in every period G.
  A late final high can last through u−1. Our first
  proposed condition, that **all** contacts occur by u−2,
  was too strong. It suffices that a failure exposes
  **some** contact by u−2 and any contact occurs before
  u. This allows both path delays to vary independently.
* [An ordinary hit](../../Pinwheel/Collective/TeamRecovery.lean)
  at time t means no further poll before t+u+4. Its veto
  includes t+4 through t+u+5. Consequently
  [every failed plan](../../Pinwheel/Collective/TeamWindow.lean)
  costs exactly one credit, independent of the number
  and position of its missing roles. Every success leaves
  the checkpoint open.
* [After j plans](../../Pinwheel/Collective/TeamScan.lean),
  F has one spare credit, p−j for remaining plans, and
  one more for every success so far. In the tail the
  plan mask runs high once more. Its final low tick has
  disappeared by the next poll. The [counter edge](../../Pinwheel/Collective/TeamCount.lean)
  is exactly E+4+R·successes+δ with δ in {0,1}. There is
  no per-credit accumulation of error.
* The other generator opens for two ticks starting at
  each checkpoint. An [ordinary waiting guard](../../Pinwheel/Collective/TeamReader.lean)
  sees the first success. If there is none F is down to
  the spare credit at E. Its terminal veto lasts a single
  tick and is gone by the extra checkpoint. The reader
  finishes at T+u+3+G·first+4+δ. Both readings reject
  offsets outside 0 and 1.

[Network](../../Pinwheel/Collective/TeamNetwork.lean)
takes raw contacts, launches and final-command conditions,
a passive bus from the senders and a clock contract.
Reader takes the corresponding guard and probe clock.
The periodic cell and private stream lemmas discharge
the waveform conditions given the matching command and
program obligations. Existence of arbitrary physical
fanout, synchronous clocks, rise times, host implementation
and qualification of fabricated hardware lie outside the
proof. The interval bounds have to fit the fields. With
a single two-tick probe cell, G−3 low cycles must fit in
256 and the first detector and plan gate also have to fit.

## Can one bit of the count be harder than existence?

Before the full checks, try this stronger prediction. Even
learning **parity** of the number of complete teams costs
at least qᵖ first-match tests with both polarities allowed,
p ≥ 3 and r ≥ 2. Compare 24¹⁰ = 63,403,380,965,376 with
a list having at most 25¹⁰−1 tests. The same lower bound
would hold for the count, without asking for first.

Set all but two volunteers in each role to zero. A local
restriction chooses a representative of each role by a
fair coin. All others are zero. Turn the representatives
on except for one uniformly chosen role whose representative
remains a free bit. Put independently chosen local restrictions
on every plan. Every free bit flips parity.

Consider the first test accepting any assignment of the
remaining bits. The test must fix parity on all its accepted
completions. In particular at any accepted point flipping
**any one** free bit must make the test fail. Two inverted
lines have at most two witnesses whose preservation keeps
the test true. That cannot work for p ≥ 3. Otherwise write
the test as C and not B for two signed conjunctions. Within
each plan either C separates its two possible inputs, or C
is true at both and B separates them. Try to show that for
any such C,B at most one in q local restrictions can do this.

* If a conjunction forbids both volunteers in one role
  it can hold only by choosing that role to be free.
* With no such role, try for 1/(2q) per conjunction.
  Prescribing m nonempty roles costs 2⁻ᵐ to match their
  chosen representatives. For m positive requirements
  there are at most m ways to separate. If m is zero,
  there must be exactly one forbidden representative.
  Changing the coin of one mentioned role precludes
  exactly one on both choices.
* Check the exceptional case where B forbids a whole
  role by allowing one additional free position after
  matching C. For a fixed choice of representatives, any
  forbidden representative in C already dictates the
  only possible free role.

Also compare a listener that remembers at most k hits
over T tests and can choose any new test after every
observation. When every positive test is a conjunction,
taking the first possible path (hits before misses) should
leave just **one** conjunction, of its positive tests.
This suggests Σ_{j≤k} binom(T,j) ≥ qᵖ. Compare by testing
groups of roughly p/k plans and counting one hit per
group. Try to include both polarities with an explicit
weaker bound. This space of histories counts information
available to the decoder. Distinguish it from the number
of bits in the receiver's implementation.

Check every pair of local signed conjunctions through
three roles (with contradictions), and larger directed
cases or independent finite counts if useful. Test the
existence estimate with one inverted input more sharply.
For a plan with no forced negative that can rely on an
extra negative disjunction, several possible missing
roles might help. Check whether their advantage is
cancelled by other choices of representatives. Try both
six and seven live roles per plan in the large case.
Stay within the original search and pulse limits.

## Can the count address another party's information?

[The addressed read](collective-addressing.md) follows this experiment.
Use a second variant of F. On an unused output pin keep
the low enable active in **both** phases. If this provides
an unbroken veto until just after completion, connect that
pin to the wait input of a one-bit receiver. On the receiver's
data input give a different answer for each possible count
using just the passive net and ordinary devices. Try two
answers.

* A single periodic stream alternates low and high every
  R ticks. Return the parity of the number of complete
  plans through RX, without timestamp arithmetic.
* Provide a different private decision per count, by
  giving each of p+1 additional participants one slot.
  The receiver should get just the bit indexed by the
  actual number of complete plans. A useful example is
  whether the corresponding price tier has any objector.
  Try to reuse the date index as an input to further logic.

Check for a gap at any cell boundary or poll. Predict a
first open tick from E+R·count+5 to E+R·count+7 including
both path uncertainties. Place data with setup and hold
around this entire interval. Include a change of label
without changing the count, a change of count with no
change to the labels, the constant and alternating tables,
and a skew violation. Compare clock, pin, message and
service costs with external timestamp decoding. Budget
this variant separately, up to five million additional
simultaneous source edges including pilots and 100,000
pulse predictions, single-thread proof development, same
runner and digital boundary. Select replay after checking
source. Preserve the ability to recover first on the
other output if useful.

## A limit reached by counting switches

[Passive.scale](../../Pinwheel/Collective/PassiveCount.lean)
checks the predicted 63,403,380,965,376 lower bound for
count **and** its least significant bit. It uses a roster
with the very same [Full and hits](../../Pinwheel/Collective/TeamNetwork.lean)
as the network theorem. The restriction to two volunteers
is sufficient for a lower bound with more. Fix any others
off. The proof is uniform in p ≥ 3 and q ≥ 1.

The comparison allows arbitrary private waveforms on
two passive lines. Each owner has one bit. Whether a
line is high at a fixed tick is a conjunction of signed
literals, including constants or conflicts. Every tick
can ask different questions. With two positive inputs
the intersection is one conjunction. Inverting one or
both gives the other [two cases](../../Pinwheel/Collective/PassiveTest.lean).
A listener with no local input reports any function of
the first hit or a default if there is none. Which test
to ask after a string of misses is fixed. Free clocks,
launch and computation of private waveforms, even an
arbitrary table for the decoder. Charge one per test.
There is no feedback from anything else computing on
these lines. The result does not cover local processors
counting samples, multi-bit owners or additional guards.

The [packing](../../Pinwheel/Collective/PassivePack.lean)
works exactly as proposed. There is even a direct code.
With q coins plus a free position, keep just the coins.
If the free position is a prescribed positive, flip that
coin. Every prescribed positive has a known original
coin, since it had to match. Otherwise a forbidden
representative identifies the position. If B bans a
whole role, reserve that role for the case where C
does not identify the position. No flip there. If no
whole role is banned, [save a bit](../../Pinwheel/Collective/PassiveHalf.lean)
on C and on B separately and use that bit as a tag.
A nonempty set of prescribed positives lets one serve as
the default. With only forbidden inputs, erase one
mentioned coin. Its value is recoverable from whether
a different forbidden representative was chosen.
This gives at most (2ᵠ)ᵖ restrictions per test, out of
(q·2ᵠ)ᵖ in all. [Every restriction](../../Pinwheel/Collective/PassiveList.lean)
needs a test. On the hardware even the count guard F
alone escapes this model by remembering its earlier
matches and temporarily ceasing to listen.

### Can we get an exact price?

Try one more local option. Instead of selecting a free
role, allow all the representatives in a plan to stay
on. For a conjunction, use the same code and reserve
the all-on choice for the case with no forbidden
representative and no flipped coin. Only one global
choice of roles is constant, when **all** plans stay
on. This predicts an exact (q+1)ᵖ−1 for conjunctions.
For k positive hits the path bound should strengthen
to Σ_{j≤k} binom(T,j) ≥ (q+1)ᵖ including the empty
path. Check it for adaptive decision trees.

## The exact price of waiting for one match

[Passive.samePrice](../../Pinwheel/Collective/PassiveSorted.lean)
proves both directions. Give a passive receiver any sequence
of conjunctions of private literals of either sign. The
**minimum** number of tests for count or for parity is

```text
(q+1)^p − 1.
```

For 10 plans of 24 roles this is 95,367,431,640,624.
The restriction to conjunctions concerns the shape of the
test, not the polarity with which a volunteer can encode
a bit. An input comparing the resolved line itself with
zero is stronger. That case still has the 24¹⁰ bound.

A [witness](../../Pinwheel/Collective/PassiveWitness.lean)
picks no role in a plan, or picks one role claimed to
lack volunteers. A single high-level test can verify all
claims at once by testing the absence of every volunteer
at those roles. Try the witnesses in increasing order of
the number of plans with no claim. The first one to pass
reports the exact number of complete plans. The final
witness is free as a default. This is an abstract list.
No one has to materialize its trillions of instructions
for the proof. The upper bound works with any number of
volunteers. The lower bound uses two independent bits
per role.

To see the lower bound, include the all-on option
in the [local packing](../../Pinwheel/Collective/PassiveExtra.lean).
Add a fictitious first role and fix its coin to false.
Choosing that role to be live is equivalent to leaving
every real representative on. Since the fictitious role
has no literal, reserve it for the default in the code
and erase its unchanging coin. Every conjunction can
therefore be responsible for at most (2ᵠ)ᵖ of the
((q+1)·2ᵠ)ᵖ restrictions. Include the receiver's default
as a final empty conjunction. Each restriction must have
some surviving test, even one with no choice left.

### How much does an event buy?

[Passive.history](../../Pinwheel/Collective/PassiveHistory.lean)
allows an arbitrary decision tree. Count time T in tests
and budget k positive matches on each actual input. The
questions, their signs and the number of tests can all
depend on previous results. Every conjunction is allowed.
For either answer we obtain

```text
Σ binom(T,j)  ≥  (q+1)^p        over 0 ≤ j ≤ k.
```

On a restriction follow the [first possible path](../../Pinwheel/Collective/PassivePath.lean),
preferring matches to misses. Every miss was inevitable
given the earlier matches. Hence all completions meeting
just the positive tests on that path reach the same leaf.
Those tests together are one conjunction. The same packing
applies at that leaf. Account for branching by keeping
the pairs (remaining tests, remaining hits). A hit spends
both, a miss only one test. The recurrence in
[quota](../../Pinwheel/Collective/PassiveTree.lean) with
unit leaf cost is precisely the count of subsets of at
most k positions, by whether they contain the first one.

Split into k groups of plans, sizes ⌊p/k⌋ and ⌈p/k⌉.
Use one list per group. After a hit continue to the
next group. With a group of b plans, the last answer is
known even after (q+1)ᵇ−1 misses. Store the running sum
or its parity. The worst-case test count is the sum of
these list lengths. For k=p it is pq. This comparison
gives all question selection and accumulation for free.
The hardware stores a credit balance and the time of its
next poll. It does not implement an arbitrary adaptive
decision tree. Its clocks include digital guard timing
and host service.

### Extra inverted inputs

Can we sharpen the bound when either line can be inverted
at each node? A path with j hits has at most 2j additional
disjunctions after merging all its conjunctions. A loose
estimate assigns each row one of the disjunctions, allowing
one of (2j)ᵖ codes per restriction before using the local
packing. But at a matched point a given disjunction can
be broken by flipping **at most one** plan's free bit.
Try accounting for each extra disjunction using one plan
or none. When 2j < p, a path made entirely of inverted
inputs cannot account for all p flips. Look for a
(p+1)^(2j−2) bound instead.

### A bound for either polarity

[Passive.polarities](../../Pinwheel/Collective/PassiveRegion.lean)
proves the following bound. For j ≥ 1 put a = 2 when
2j < p and 1 otherwise. Charge each possible path with
j matches a weight

```text
w(j) = min(q^p, (p+1)^(2j−a)).
Σ binom(T,j) w(j)  ≥  q^p       over 1 ≤ j ≤ k.
```

Use all p free switches. There is no constant restriction.
When a match of an inverted input would break on flipping
a switch, its underlying conjunction failed in exactly
that plan. [At most one plan](../../Pinwheel/Collective/PassiveClause.lean)
can be responsible. For a path with a positive input,
combine all the non-inverted tests into C. Use one
inversion with C as in the first-match bound. For each
further inversion [override the local code](../../Pinwheel/Collective/PassiveAssign.lean)
for that one plan or change nothing. This costs a factor
of p+1 per extra inversion. If all inputs are inverted
we can start with an empty conjunction but must account
for an extra inversion. This is needed only for 2j ≥ p,
since otherwise [some flip](../../Pinwheel/Collective/PassiveUnion.lean)
cannot spoil any match. The weight is a bound on how
many times as many restrictions a leaf may cover as
one test. The minimum with qᵖ caps it at the whole space.

### A different regime to test

The two bounds count histories. For large k, try to make
each test **settle as few roles as possible**. Keep some
roles assigned and covered and the rest completely private.
A conjunction is either true on every remaining completion
or one can force a miss by settling at most one more role
as covered. Can inverted lines force two? Try resolving
a missed test by covering at most one role, and a hit by
covering at most two. This predicts T ≥ pq for high tests
alone and T+k ≥ pq and 2T ≥ pq with both polarities.
Look for matching strategies. Start each plan by checking
for single empty roles, then check for filled pairs in
the opposite polarity. Test the odd q case separately.
Keep the same counting, public waveform and search budgets.

## How much does asking less save?

The [existence calculation](collective-existence.md)
gives a separate lower bound of 461,608 tests when
just one complete plan would suffice. It uses the
permitted two polarities and improves on the proposed
262,144. This is a written restriction argument with
finite checks. The exact price and adaptive path bounds
for parity above are Lean theorems. Here are the
[computed prices](../../scripts/collective/team_passive.py)
from those history bounds for 10 × 24 × 2.

| Maximum hits | Lower bound either polarity | Lower bound conjunctions | Grouping upper bound |
|---:|---:|---:|---:|
| 1 | 63,403,380,965,376 | 95,367,431,640,624 | 95,367,431,640,624 |
| 2 | 1,023,715 | 13,810,679 | 19,531,248 |
| 3 | 2,963 | 83,021 | 421,872 |
| 4 | 173 | 6,918 | 32,496 |
| 5 | 23 | 1,630 | 3,120 |
| 10 | 8 | 117 | 240 |

These lower bounds count the room available in histories.
At the bottom, different histories can still have many
untested volunteers. That is the motivation for the
second argument about settling roles.

## Team experiments on pins

All four suites passed on source, RTL and guard-03
functional cells at `2d49117c`. The reports for
`team-01` agree byte for byte between RTL and gates.
All original source fields agree apart from mode
and partitioning. The 26 sessions each way include
**4,578,524 chip edges** in total and the two wrong
answers caused by the extra lag. Sorted trace digest
`a36c5fcfdacb750dee6d3f6ba13f9d66a2b49a317991c0490c5d507dea810f18`.
These are digital, pre-edge tests. Oversubscribed
drivers, pull-up and loading, clock alignment, board
timing and real hosts remain open.

[The program generator and oracle](../../scripts/collective/team_pins.py)
executed all 26 cases on the simultaneous source model.
Host pulse tests checked every assignment and every
static zero or one delay per tap on (1,2,2), (2,1,2),
(2,2,1) and (2,3,1), totalling 38,912 runs. A first
boundary test tried 43 roles. The two-tick strobe needs
a low field of 6q−1 = 257, just too large. The two-answer
program accepts **42** roles per plan. The credit limit
is 65,534 plans. These are field bounds. The two limits
together are far beyond the devices simulated here.

### Two clocks and two detectors

Fixed wiring across each pair. Gaps and trigger offsets
are in core clocks. Results and finish times count from
cold reset. START offsets below are relative to the end
of the 736-tick installation. Every program has two
words, with no TX or RX data. Each chip has a host.
Commands include installation. Summed service times
are transaction clocks across the dedicated host ports.

| | 8 × 4 × 4 | 10 × 24 × 2 |
|---|---:|---:|
| Chips including senders | 132 | 484 |
| Passive nets, directed taps | 4, 131 | 4, 483 |
| Plan width, repeat gap, recovery | 12, 26, 16 | 72, 146, 76 |
| First plan reference | 876 | 936 |
| Changed chip and START | 16, 38 to 56 | 50, 98 to 176 |
| First complete plan before and after (0-based) | 7 to 0 | 9 to 0 |
| Corresponding BUSY falls | 1,077 to 895 | 2,330 to 1,016 |
| Count before and after | 1 to 2 | 1 to 2 |
| Corresponding BUSY falls | 1,104 to 1,120 | 2,477 to 2,553 |
| Fixed finish for each pair | 1,622 | 3,566 |
| Commands and runtime replies | 660, 264 | 2,420, 968 |
| Aggregate host transaction clocks | 161,700 | 592,900 |

At scale the count guard polls a single line with 480
drivers, enabled by a plan mask. On the original run
the first failed plan spends a credit at tick 270 after
installation. It repeats at intervals of 146 until
1,438. The last plan works. F spends the last two
credits at 1,661 and 1,737 in the tail. When one more
person joins, the hit at 270 disappears and everything
through 1,737 remains aligned. F now has one more
credit, spent at 1,813. The new bit has changed both
results while leaving every program, packet payload
and reply unchanged.

These paired inputs and delays are the same as in
[the general compiler](collective-timed-formulas.md#one-changed-start)
at scale. Its 494 chips gave the first plan at 2,798
or 2,834, and finished at 3,229. The specialization
saves ten chips, ten passive nets and 16 directed taps,
finds the winner earlier in this pair and supplies the
count. The general compiler finishes **337 clocks sooner**
under the fixed service policies. Both pay for a long
initial wait, dedicated clocks and independent placement
of sender launches. Neither cost is a direct processor
benchmark. The smaller pair uses different wiring with
independently drawn mixed delays.

### An error in either direction

The lag controls move only the first volunteer's tap
from one to two. If the plan mask opens early, this
can expose an empty tick in a full plan. With a later
mask the delayed pulse can instead hide a genuine
vacancy next door. The two pairs of predicted responses
are (2,0) to (1,1) and (1,1) to (2,0). Both occurred
with all replies unchanged. Merely validating the
timestamp format would accept the wrong answers.

### Replay decision

Include every case. Select four suites on a fresh
[runner tag](collective-protocols.md#replay) with
up to 4.6 million edges each on RTL and functional
cells and at most four workers. Compare all source
fields except mode and partitioning and require
byte-identical suite reports across implementations.

```text
--suite team_controls --suite team_small --suite team_plans --suite team_scale
```

## Exact time after one hit per plan

The [adaptive comparison](../../Pinwheel/Collective/PassiveFrontier.lean)
is now sharp for an important regime. Suppose k ≥ p.
For q even and positive, or q odd and at least five,
the **exact** worst-case number of tests for count or
for parity, allowing both polarities, is

```text
max(ceil(pq/2), pq−k).
```

For conjunctions alone the answer is pq for every q.
At q = 3 and k = p the mixed optimum is 2p. Finite-width clocked hardware is a
separate question. Here each adaptive test can be
chosen after any answer. The decoder may retain a
whole path. One input bit per volunteer is essential.

At 10 × 24 × 2, [scaleTime](../../Pinwheel/Collective/PassiveFrontier.lean)
gives 230 tests with ten hits, 180 with 60 and 120
with 120 or more. With positive tests alone, ten hits
and 240 tests are simultaneously possible. The count
guard F has ten opportunities to spend a credit in
the plans, and a separate timed discharge at the end.
It implements the positive scan by repeated waits
and a fixed recovery interval. It needs spacing and
service clocks that are free in the mathematical model.
This comparison says why **ten** meaningful matches can
be so much more powerful than one.

### Charging a probe

[Leave roles unsettled](../../Pinwheel/Collective/PassivePosition.lean).
Fix a settled role to have exactly one volunteer. If a
conjunction can be false, pick a violating literal. By
settling at most one further role we can make that literal
false permanently. The input can be either zero or one
since its counterpart can be set to the other value.

* Test a positive conjunction this way. It either already
  holds or can be forced false at cost at most one role.
* For mixed polarity resolve the positive conjunction
  first. If it always holds, resolve the remaining one.
* For two inverted lines, force a failure of the first
  underlying conjunction if possible, then do the same
  for the second. If the second is invariably true now,
  the test has missed at cost at most one. Only a hit can
  require settling two new roles.

These [responses](../../Pinwheel/Collective/PassiveProbe.lean)
leave all unsettled bits independent. At a leaf even one
free role would allow a single-switch change in the answer.
Thus [T + min(T,k) ≥ pq](../../Pinwheel/Collective/PassiveSettle.lean)
with both polarities and T ≥ pq with high tests alone.
This is a worst-case lower bound. Particular inputs can
be settled much sooner.

### Matching programs

An [algebra of adaptive tests](../../Pinwheel/Collective/PassiveProgram.lean)
adds time and hit budgets for sequential composition, even
with a continuation chosen by the earlier result. For
branching use the larger budgets, subtracting the
positive test from the allowance of the hit branch.

1. Give a plan d hits for 1 ≤ d ≤ ⌊q/2⌋.
   [Ask for an empty role](../../Pinwheel/Collective/PassiveRoles.lean)
   at each of the first q−2d roles. A hit fails the whole
   plan immediately. Then test the remaining d pairs
   for **both** roles filled, by inverting the two inputs.
   Stop the plan at any miss. Time q−d, at most d hits.
   If only positive tests are allowed, check every role
   singly until one fails. Use one hit.
2. [Sum the answers](../../Pinwheel/Collective/PassiveTally.lean)
   across plans. This realizes every budget from p to
   p⌊q/2⌋. That suffices for even q.
3. When q = 2m+1 and m ≥ 2, take any
   [two plans](../../Pinwheel/Collective/PassiveOdd.lean).
   Ask whether their two first roles are both filled.
   If so check the m remaining pairs of each. If either
   is missing, check whether the first plan's first
   role is empty. When it is, drop that plan and spend
   at most m+1 more tests on the second. Otherwise drop
   the second and check just m pairs in the first.
   This costs at most max(1+2m,2+m+1) = q tests and
   at most q hits for both answers together. Each pair
   of plans trades one extra hit for a saved test.
   There are enough disjoint pairs to reach ⌊pq/2⌋ hits.

The cross-plan branch matters. Asking all roles of one
plan before looking at the next costs an extra test per
pair at these odd widths. At width three the arithmetic
in the miss branch fails. This example illustrates why
the best composition can mix tasks even when the final
answer is just a sum.

### The first unresolved odd case

Can two plans of three roles with two volunteers per
role be counted in three adaptive two-line tests?
Check even parity. Try a decision tree with any
signed literals driving the two passive inputs at
each node, either polarity, arbitrary Boolean answers
at the leaves. Permit input-independent true and
false tests. If negative, look for a small finite set
of rosters witnessing the failure. Verify against an
independent encoding or by a direct argument. If
positive, exhaust all 4,096 rosters on the witness.
Check the five-role and two-role constructions as
controls. Use the existing local tool paths with a
single solver, at most two million live assignments
or Boolean constraints per instance, one study at a
time. Reserve 20 minutes solver time across attempts.
Keep inputs and diagnostics for every run in the
study's generated output directory.

[Two plans need four, three need five](collective-triples.md).
The third plan makes it possible to share the cost of
distinguishing the survivors of a failed joint test.
