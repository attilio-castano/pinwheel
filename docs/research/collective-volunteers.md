# Can unequal rows buy more subscriptions?

The [address compiler](collective-invitations.md)
maximizes the number of singleton addresses. A
fleet could trade a few of those addresses for
many [private group choices](collective-subscriptions.md).
That objective might prefer **unequal** widths.
In particular the argument forcing five rows of
three works from 379 users upward. The construction
with eight listeners for every omitted address
goes down to 360. Try to close the gap.

## Prediction and limits

Start from `3cb4e61b`. Use the existing
[invitation limits](collective-invitations.md)
with one proof thread and fresh
`volunteer-proof-*` builds. Keep the original
positive masks and unconditional waits, one
set of masks supporting every singleton,
25 slots including all overhead. No additional
simulation for this step. No changes to clocks
or chips. Count a listener once if it has
any requirement with two or more alternatives.
Try to prove **for all populations and schedules**

    n private calls and at least c flexible listeners
      ⇔ c ≤ n and 8n + c ≤ 3240.

If correct, the same price holds when all c bits
must be usable at once on some reserved calls
while permitting every combination of consent.
A common group call for everyone is a separate
requirement. The 400-person case already gives
a single simultaneous call for all forty.

## A way to attack the gap

Any competitive schedule besides five threes
should have just one two, three threes and a
four. If so the layer sizes are 1,15,89,261,378,216.
Charge for every enrollment by rank as in the
[weighted inequality](collective-invitations.md#the-weighted-bound-holds).
At these prices near-full enrollment forces
most of the names to have rank four.

Try a second charge on the **same** enrollments.
On rank four, each unoccupied name has at most
nine usable neighbors. On rank three, any name
can be extended to at least eight ordered pairs
of neighbors, because the two unfilled rows
admit at least two and three letters respectively.
The number of pairs may vary. Charge a little
less on the lower ranks to account for this
variation. Combine the two price inequalities.
If the estimates fail, retain both the failed
bound and the schedule which defeated it.

## Both prices hold

[VolunteerLayer](../../Pinwheel/Collective/VolunteerLayer.lean)
proves a stronger tradeoff than required on the mixed grid.
Let A and B be enrollments and flexible enrollments at rank
four respectively, C the flexible enrollments overall. Then

    261 A + 378 (n − A) ≤ 261 × 378
    9 A + 8 (n − A) + B ≤ 9 × 378
    C − B ≤ n − A.

The first line comes from the sizes of the largest layer
and its largest rival. The second line needs legal replacement
letters. [Count the ordered pairs](../../Pinwheel/Collective/VolunteerPools.lean)
at their common partial name and again at their destination.
[Eight and nine](../../Pinwheel/Collective/VolunteerTarget.lean)
are checked on individual names. [The transfer](../../Pinwheel/Collective/VolunteerRates.lean)
charges any antichain without enumerating sets of addresses.

For n ≥ 361 the first line forces n − A ≤ 37. Thus
8n + C ≤ 3402 − n + 2(n − A) ≤ **3115**. This is
a ceiling. No claim that it can be attained. Local single-thread
builds `build/collective/volunteer-proof-01` through `06`
check these lemmas.

## Only two shapes

[Competitive.shape](../../Pinwheel/Collective/VolunteerShapes.lean)
rules out all other widths above 360. A zero-width row could
be removed, leaving at most 24 slots for at most 297 users.
The remaining comparisons use
[balancing](collective-invitations.md) subject to zero, one
or two fixed widths. The row count has to be five, using the
whole budget. Each width is between two and four. If one is
two the rest are threes and one four. Otherwise the sum
forces five threes. Permuting rows may change when a listener
drops out. It preserves the answer after the final row and
the option count.

[VolunteerMasks](../../Pinwheel/Collective/VolunteerMasks.lean)
extracts the legal replacement from the actual requirement.
[necessary](../../Pinwheel/Collective/VolunteerCharge.lean)
covers arbitrary rows, including multi-bit publications and
participants who have more options than they use. For n ≤ 360
just count the participants. The proof uses no assumption of
a common group call. Builds `volunteer-proof-07..10`.

## Exact, including useful calls

[frontier](../../Pinwheel/Collective/VolunteerTrim.lean)
gives both directions of the prediction for arbitrary
natural numbers n and c. The proof of `useful` supplies
exactly c second addresses. Take the full 360-place
roster for smaller populations, dropping any excess
participants. For larger populations take 405−n
centers. Withdraw the extra options if fewer than
the maximum are needed.

[Roster.private_call and Roster.group_call](../../Pinwheel/Collective/VolunteerRoster.lean)
give the pool and cost for the dispatch compiler. For
every consent vector the first selects exactly the
named participant. The second selects exactly those
who consented and share the requested backup.
This includes groups reduced to one member. Each
publication takes 25 slots. Neither proof bounds
the cost of loading the programs, or hides a round
of group coordination in the host.

Builds `volunteer-proof-11..12` and direct axiom
checks on these four theorems use only propext,
Classical.choice and Quot.sound. This closes the study.
There was no new simulated run. The small finite
comparisons and proofs replay from source. The local
logs can be regenerated. Existing physical limits and
retention decisions remain unchanged.
