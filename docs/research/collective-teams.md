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
