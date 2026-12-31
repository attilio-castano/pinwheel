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
