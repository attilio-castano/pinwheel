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

### Why the second counter buys at most one site

[Counters.two](../../Pinwheel/Collective/FlowMetersBound.lean)
proves that n jobs require at least n−1 **ready**
sites. It even allows additional initially occupied
sites and knowledge of all the individual detector
bills. The proof keeps an explicit count of the
remaining sites at each decision. Call a site fresh
when still ready. We construct prefixes with exactly
one grant per job.

1. If B would occupy anyone fresh, issue B. Failing
   that, try A. Each such grant spends a fresh site.
   The answer rule has to work for the entire suffix.
   [Solves.tail and decreases](../../Pinwheel/Collective/FlowMeters.lean)
   justify the induction, including the charges.
2. Suppose neither vote at a job before the last
   could occupy a fresh site. With a final B vote
   [erasing](../../Pinwheel/Collective/FlowMetersSeal.lean)
   the 4 versus 5 difference, both meters are forced.
   One must sample A alone, one B alone. Otherwise
   they miss a deletion. So this job can conceal
   an error of one count in **either** counter.
   Use a correct single grant here in the good
   word and add the missing vote here in the
   faulty word.
3. [Strengthen](../../Pinwheel/Collective/FlowMetersTwo.lean)
   the induction hypothesis. Start the suffix
   following B at the untouched job. On continuations
   ending without an A vote, even a loss of **one**
   in one counter with no other difference can no
   longer separate a valid and an invalid word.
   When some site is already at 4, this restriction
   on the end of the word matters.
4. Hence every later job where no fresh listener
   could see B [requires both meters to sample B
   alone](../../Pinwheel/Collective/FlowMetersNeed.lean).
   Continue spending sites, preferring B. If an
   earlier job required no fresh listener, every
   later job must spend one, even the last.
5. [The last step](../../Pinwheel/Collective/FlowMetersEnd.lean)
   needs care. After B there is no remaining phase 4.
   If nobody is fresh, both meters must sample B.
   Adding A to the last B now goes unseen. When we
   had to choose A just before the end, assume all
   listeners were spent by then. Both last jobs
   must sample B alone on both meters. The collision
   **A, B** versus **both, neither** from the first
   proof applies directly.

This bound allows a decoder of the full counts and
records. A dedicated memory for every time would
defeat step 2. Local `flow-proof-282..287`,
standard axioms.

### Where the third sum changes the answer

The [conversion](../../Pinwheel/Collective/FlowMetersScore.lean)
takes one meter's masks and the same detector
contacts into the original passive model.
[One and two sums](../../Pinwheel/Collective/FlowMetersSave.lean)
reuse `Cover.correct` there. Use the **first** job
as the distinguished job. This leaves the entire
ordinary monitor on a suffix and costs no extra
initial holds. Sample just A and just B respectively
on the first job. No standby listener for it.
On all remaining jobs both masks ask for both
votes. If D is the number of duplicates on those
jobs, the sum of the two counts is

    A₀ + B₀ + 2D.

Require one, and require all remaining standby
sites to be held. This forces the first job to
have exactly one grant, D to be zero and no
other job to have been missed.

[Three sums](../../Pinwheel/Collective/FlowMetersThree.lean)
require **no passive sites**. Ask for A, B and both
on every job. The number with exactly one grant
is the first sum plus the second minus twice the
third. This also explains why adding one event
predicate to the meter is worth considering.
A running count of **A XOR B** directly replaces
all three sums and their joint decoder when the
question is exact coverage. It does not tell the
next stage *which* jobs to repair. We would need
to preserve A until B, count once for the selected
relation and discharge at a specified time. No
area or timing estimate for that change. Local
`flow-proof-288..290`, standard axioms.

### Zero sums and a stronger recovery theorem

The proposed table is now exact in the stated model.
An empty word needs no observations. For positive n,
[the lower bound](../../Pinwheel/Collective/FlowMetersNone.lean)
starts by issuing B at each job before the last.
Someone must come off the ready list every time,
or deleting that grant is invisible. This also
leaves nobody at 4. On the last job compare A
with neither. At least one ready site has to
listen for A. Compare A with both. At least
one **other** ready site has to be able to hear
B even when A arrives. Two ready sites for the
last job imply n+1 in total.

[The matching program](../../Pinwheel/Collective/FlowMetersMemory.lean)
gives each job a new listener for B. All the older
sites, including a spare at the beginning, listen
for A. After each valid prefix, exactly one of
the older sites is still free. Whichever it is,
this program always has an ear for each side.
The listener just introduced becomes the new
spare after A. After B the old spare stays.

Keep the markers. The
[detector bill](../../Pinwheel/Collective/FlowMetersPaid.lean)
is the number of jobs from first contact to
the end, inclusive. Zero means no contact.
A bill equal to the entire remaining length
therefore tells us whether an available listener
heard this grant. This recovers both of its bits
and reduces the problem to the rest of the word.
`Counters.reconstruct` proves that **every valid
grant word is uniquely identifiable among all
words** from the bills alone. Local
`flow-proof-291..293`, standard axioms.

These private dates are visible in
[raw replay](../../scripts/collective/duplex_raw.py)
through the prepaid credits left to discharge.
Each additional detector contact moves that
detector's completion twelve slow ticks earlier.
This does not deliver the vector to the host or
feed it to the next vote. The distinction matters
if we care about composition.

### What can another interaction really read?

Under the same limits try removing the bills.
Keep only the four classes and zero sums. Test
for collisions on the program above and seek the
minimum number of sites under this stricter rule.
For a different experiment give an observer only
the **union** of dates, without site names or
multiplicity. Try proving validity exactly when
every date is occupied. Determine which pulses
would actually have to be available for this to
work on a shared wire. Compare this with the
already implementable one-sum solution.

## The price of carrying a result forward

No detector bills and no sums. Keep only what
another interaction could learn by continuing from
these sites. The minimum rises to **2n**. In fact
even giving the decoder all five exact final phases
would leave this bound intact. This is independent
of the number of later queries if those queries
only use this observation. Exact pulses during
earlier jobs, counters with differing residual
budgets that can saturate during a query and
subsequent access to the providers are separate
interfaces.

[The proof](../../Pinwheel/Collective/FlowMetersBoundary.lean)
uses only two tests at each job j, shown here
with j in brackets.

    B … B [A] A … A      delete the bracketed A
    A … A [A] B … B      add B inside the brackets

* Detecting the deletion needs a site that heard
  no B beforehand, listens to A here and hears
  no A later. Otherwise the prefix has already
  occupied it, the change has no effect, or a
  later A restores the very same phase 4.
* Detecting the addition needs one that heard
  no A beforehand, listens **only to B** here
  and hears no B later. A wins any simultaneous
  contact and a later B would restore phase 6.

[These 2n witnesses are all different](../../Pinwheel/Collective/FlowMetersSilent.lean).
Two of the same kind would violate the restriction
on later contacts. Two of opposite kinds would
violate the restriction on earlier contacts, or
disagree at the same job. Conversely just assign
one site to each side of each job. Their **ready
bits alone** recover any input word, including
all invalid words (`Bank.recover`). Local
`flow-proof-294..295`, standard axioms.

For one, two and three sums the previous schedules
already work with just the ready bits and those
sums. Hence the price of discarding bills in the
four-class model is exactly n−1 extra sites when
there are no sums and n is positive. It is zero
otherwise. These are bounds for **deciding**
coverage with the stated observations. Writing
out a specific policy bit or a repaired schedule
still takes an actual computation.

## The wire can check an unnamed set of dates

[Bank.exactDates](../../Pinwheel/Collective/FlowMetersDates.lean)
proves a stronger result about the n+1 program. We
can throw away every name and multiplicity. Ask
whether **every** detector bill from zero to n
occurs. This is equivalent to exact coverage.

At the first job a gap omits n and a double
grant repeats n. Repeating n leaves too few
sites for all of zero through n−1. Either legal
grant contributes n and leaves exactly the
shorter instance, with an old or new spare.
Local `flow-proof-296`, standard axioms.

### Try a collective test during drain

At `e = tape.clear`, after N active slots, the
final detector hits occur at `e + 12 (N − bill)`.
Use only n consecutive grant slots to charge the
extra listeners, after any earlier work. Finish
with no further active slots. Try **one pulse
instruction** after each such detector stream,
on a spare output. Share these outputs on their
own line. Look for the first release at or after
a fixed tick. Correct coverage should produce
one continuous low through a fixed deadline.
Use an existing guarded receiver so the input
comes from the wire. Test a second continuation
that responds to an early release. No access to
private timers or traffic transcripts by a host.

First treat the input as an arbitrary set of dated
pulses, with independent integral delays in [0,D]
from nominal starts spaced P ticks apart. Try to
characterize all widths W for which waiting
continuously distinguishes a missing pulse. For
a negative result try indistinguishable line
traces. Challenge the result with a receiver that
samples only at discrete instants. Then test the
pulse source, deadline signal and observer as
programs. Price them against the one-sum solution,
the shorter destructive check and direct capture
of every vote. Include a control with an erroneous
bit even though the host transaction succeeds.
Small comparison limits as above. Decide connected
replay separately after the raw and packet pilots.

### An exact tolerance test

Time is integral. A pulse labelled j is active at
ticks in `[Pj+a, Pj+a+W)`, with a in [0,D]. A
wire is active whenever any pulse is. Give the
detector of a gap the interval from D through
`P(n+1)−1`, inclusive, to test dates zero to n.
The detector reports success exactly when it
sees a continuous low throughout that interval.

[Line.continuous](../../Pinwheel/Collective/FlowMetersPulses.lean)
and [Line.sharp](../../Pinwheel/Collective/FlowMetersWidths.lean)
give necessary and sufficient conditions for this
test to work across arbitrary sets of dates and
delays, for D < P.

    P + D ≤ W      and      W + D < 2P

Consecutive pulses have to meet even with the
second delayed by D. If they do, a complete run
has no holes. Test at Pj+P−1. A later pulse is
too late and every earlier pulse has ended. In
the other direction, if the second inequality
fails, use positions 0 and 2. Delay 0 by D and
leave 2 on time. **Adding an on-time pulse at 1
does not change the entire waveform**. This
counterexample defeats any observer of that
line. It also works with three sources on both
sides by duplicating the pulse at 2 on the bad
side.

With P = 12 the largest D for continuous testing
is five, at W = 17 or 18. With a separate
sampling signal we can set W = P and test only
at Pj+P−1. [Each sample](../../Pinwheel/Collective/FlowMetersWidths.lean)
is then exact up to D = 11. At D = P even a
complete trace cannot distinguish moving an
on-time pulse from 1 to 0 and delaying it by P.
Local `flow-proof-297..298` with standard axioms.
These numbers refer to delays **of the dates**
after correct scheduling. They do not grant that
margin to any private TX, data capture or clock.

[What if the gap drives the next offer?](collective-dates.md)

For a direct application of the first **missing**
date, try [returning it as a vote](collective-return.md).
That test asks for the first uncovered job.
It permits duplicates. Exclusive coverage still
requires its own argument.

## Full three-job checks

[Pair](../../scripts/collective/flow_cover.py)
places two schedules, then offers destructive,
passive and dated observations or another
conflict filter on the missing jobs. Compare
all 64 × 64 schedules to two separate priority
calculations. For each pair also run the original
marker and detector clocks for both exclusive
policies, reassignment and date collection.
[The enumeration](../../scripts/collective/flow_cover_sweep.py)
combines all triangular choices of conflicts
(written as earlier-neighbor masks) and requests.

| Missing jobs | Double grants | Cases |
| --- | --- | ---: |
| no | no | 416 |
| no | yes | 299 |
| yes | no | 1,856 |
| yes | yes | 1,525 |

```sh
for k in 0 1 2 3 4 5 6 7
do
  PYTHONPATH=scripts python3.12 -B -m collective.flow_cover_sweep 3 "$k"
done
```

Local `language-cover-01`, eight partitions,
at most 23,281,664 raw port ticks each.
For both retention choices the first gap
agrees with the direct enumeration. Observing
that address alone cannot separate the first
two rows of the table. The extra passive sites
for exact coverage have a real job to do.
