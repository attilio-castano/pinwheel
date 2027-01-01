# Can two schedulers repair their own disagreements?

The [parallel composition test](collective-sharing.md)
is deliberately strict. The question now is how
to use an intentional one-way dependence. Start
from `f0b98dca`. Try the existing
[priority filter](../../scripts/collective/flow_repair.py)
twice, for two providers of the same jobs. Each
has its own set of requests and its own conflicts.
Both must keep exactly the grants they would have
made alone. For example, two sites can independently
decide how to cover a production shift with their
local equipment. A reservation is provisional until
we know about double booking and omissions.

1. Give each provider one voting time. Determine
   whether a program using only the early time can
   run on the late time instead without changing
   its decisions. Try to prove a general condition
   independent of the priority algorithm. Challenge
   it with an expiration.
2. In the same slots attach a third, passive bank.
   Job j listens to both providers' decisions at j.
   Let the meter observe both votes in these slots.
   Try to check **exactly one reservation for every
   job** in one extra slot. Also try to run a third
   assignment on just the missing jobs with no
   intervening read. Determine what we know about
   each job, and what information has been lost.
3. Test the price of knowing what nobody did. Try
   to prove a lower bound for initially ready passive
   records, kept markers and an arbitrary continuation
   of those records. Pay attention to the asymmetric
   roles of phases 4 and 6. Challenge any lower
   bound that only applies without a meter, under
   fixed direction of communication or with private
   inputs already distributed to many different sites.
4. Compare serial and simultaneous scheduling, a
   direct controller with access to the inputs, two
   separate links and the option of bringing grant
   lists to a common host. Pay for input placement,
   commands, private and public connections, clocks,
   the single result bit, time and tolerance. Include
   a degenerate case where checking only for duplicate
   grants suffices.

## Comparison

Use the existing [small comparison limits](collective-language.md#comparison-contract)
and [sharing contract](collective-sharing.md#contract-to-test).
One proof thread while the calendar is in flight.
Use the existing composition, priority, tap, packet
and replay machinery. Enumerate small input spaces,
check every boundary and both sets of charges,
and run independent raw-clock and timing controls.
Keep a separate connected decision for later, after
seeing costs. No hardware change.

## Moving a program across the slot

[Lane.retime](../../Pinwheel/Collective/FlowLane.lean)
takes any list of votes, including a separate
keep or expire choice for each. Use only A and
only the three incoming states ready, 4 and 5.
Move the offers, listeners and markers to B.
Move 4 to 6 and 5 to 7. Every output vote moves
accordingly. Both charges stay exactly the same.

Now try simultaneous operation on one line.
Given equal lengths and the corresponding start
conditions on each side,
[Lane.rule](../../Pinwheel/Collective/FlowLanes.lean)
gives the exact obstruction with the two original
marker choices.

* Some A site is at 5.
* No A vote arrives and A expires.
* A B vote arrives.

That vote holds the A site at 6 just when it
should become ready. In the opposite direction
the same problem never occurs. This explains why
swapping the **roles** can be an optimization
even though running alone each side can do the
same work. `Lane.result` uses the sharing theorem
to preserve all reads on the respective sides,
all phases and each site's two bills. For words
without expiry, `Lane.direct` needs no dynamic
test or enumeration of possible inputs.
Local `flow-proof-275..276`, standard axioms.

## Can the final meter count replace the passive sites?

Strengthen the lower-bound question. Use an arbitrary
fixed listener mask per site and job, and any fixed
meter mask per job. Keep both markers throughout.
Start the observers ready and never allow them to
offer during the n grants. Require a correct answer
for independently arbitrary sets of awards. This
includes empty conflict graphs and arbitrary request
bits. At the end allow an arbitrary decoder of all
the following.

* The **sum** seen by the meter. The final policy
  can be arbitrary.
* Each passive observer's final continuation class,
  including 4 versus 5.
* Even the detector bill of each passive site.

The decoder has no access to the providers, to
private TX or to earlier waveforms. The cost of
delivering any richer record is a separate question.
Is one site per job still necessary to decide exact
coverage? A count alone might miss the *position*
of an error, while a sequence of samples could
see it. Try the following hard family.

At each job except the last, issue a single grant
whose deletion leaves the meter unchanged. Use
A if the meter asks for just B, otherwise B. Use
B on the last job. The last marker can erase every
difference between old A holds. If a deletion
matters, somebody may have had their **first**
contact at that job. This might require n−1 sites.
To force one more, try removing the last vote,
adding an A vote, or moving the last B vote one
job earlier. Look explicitly for an illegal
collision of the final registers **and** all
counts. Try to invalidate the argument if exact
private pulses, other markers or more meter
information are available.

### An n-site lower bound even with arbitrary decoding

[Cover.bound](../../Pinwheel/Collective/FlowCoverLast.lean)
proves the conjecture, for all lengths including
zero. [The observation](../../Pinwheel/Collective/FlowCover.lean)
uses the four continuation classes. Exact detector
output times, in particular the distinction between
6 and 7, are outside this interface. Every site
is initially ready. All observations are of the
same n grant slots with both markers kept. Any
answer rule that is correct on arbitrary pairs of
grant strings and depends only on the specified
data needs at least n sites. There is no running
time bound on the answer rule.

1. [Invisible deletions](../../Pinwheel/Collective/FlowCoverBlind.lean).
   At each earlier job use the grant whose removal
   leaves the meter unchanged, as proposed above.
   A site already occupied before a deleted vote
   remains occupied on the same side. It pays the
   same bill. A difference between 4 and 5 disappears
   at the final B vote. A difference between 6 and 7
   can never influence the specified observation.
   If nobody has their first hit at the missing job,
   even this rich decoder cannot tell that it is gone.
2. [Charge a site](../../Pinwheel/Collective/FlowCoverCount.lean).
   Each earlier grant must therefore strictly increase
   the number of occupied sites. There are at least
   n−1 of them. If someone is still ready, we are done.
3. Assume everyone has already been occupied before
   the last job. If the last meter mask differs from
   B alone, remove the final B grant. If it asks for
   B alone and the preceding one does too, change
   the last two responses from **A, B** to **both,
   neither**. The meter still sees one B in total.
   Otherwise change **B, B** to **B, both**. A site
   already occupied at the end of the penultimate
   slot gives the same continuation class and the
   same bill in each corresponding pair. The three
   alternatives are exhaustive (`occupied`). The
   one-job case follows by deleting the unseen vote.

One implication for architecture is that replacing
the table at the end by an arbitrarily powerful
decoder does nothing to this bound. We would need
to change what information reaches that decoder.
Local `flow-proof-277..280`, standard axioms.

### One extra slot

[Cover.correct](../../Pinwheel/Collective/FlowCoverStation.lean)
gives the matching schedule without requiring the
full proposed observation. Use one standby site per
job. It listens to both times at that job and at
no other job. Keep both markers. Sample both offers
at every job. The meter increments exactly when the
grant is duplicated. A standby site remains ready
exactly when there is a gap. Ask for an A vote
from **all** standby sites in one more slot. The
answer rule is now a zero test on the sum of the
number of duplicates and one indicator of any gap.
No need to send an n-bit gap vector to a controller.
The formal `sufficient` result uses readiness to
decode. The additional public vote and actual
transport still need to be connected. Local
`flow-proof-281`, standard axioms.

## Trade time for space, or change the meter

Try to retire the two sites for a job together at
their **last** offer. Let each listen to the other
provider's decision in the very slot that records
its own grant. The [last-use rule](../../Pinwheel/Collective/FlowPlace.lean)
should preserve the original public grants and
relay bills even if the input to later decisions
was produced by the same vote. A duplicated grant
would leave both sites held, like an omission.
Expect one survivor for each correct job. Can we
test two such jobs per slot with the existing
meter? Charge the reads and the loss of the two
original registers. Compare with a monitor that
keeps those registers.

Also ask how many independent counters, each using
the current meter's masks, would remove the need
for any standby site or re-query. Allow an arbitrary
joint decoder of their full counts, a stronger
interface than the deployed table. Compare with a
single change of the event predicate, counting when
exactly one vote arrived. Test both directions
under the same arbitrary-input condition.

## A possible resource curve

Keep the passive model and the independent arbitrary
grant words. Give the decoder c sums of present-day
meter predicates with separate predetermined masks,
plus the final four classes and the individual
detector bills. This is a mathematical comparison.
Combining exact counts and reading out every bill
would need its own implementation. For n positive,
test the following proposed minimum numbers of
standby sites.

| Sums | Proposed minimum |
| ---: | ---: |
| 0 | n+1 |
| 1 | n |
| 2 | n−1 |
| 3 or more | 0 |

Try recording the actual first contact when there
are no sums. Start with a spare site. At job j,
let all older sites listen to A. A new site listens
to B. A good prefix should leave exactly one of
the introduced sites free. The first error gives
zero or two first contacts at the wrong time.
Compare with the case where the controller sees
only the final four classes.

Two sums may be enough to absorb **one** job. Use
the same duplicate count in both until the final
job, then assign the masks separately to A and B.
For necessity, try to exhaust listeners before the
last job. If a fresh site will notice a B vote,
use it, otherwise try A. Two earlier jobs that
cannot be noticed by any ready listener might
require more than two counts, even in isolation.
One such job could also conceal a change at the
end, by moving the count between positions.

Three separate sums can compute the number of
correct jobs from the two marginal counts and
the overlap count. Compare with computing that
number directly with one extra event predicate.
Include the zero-job and single-job boundaries.
Continue with the same local proof and small
comparison budgets.
