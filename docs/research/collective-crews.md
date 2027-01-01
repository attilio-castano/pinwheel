# Let the bidders themselves remember a failed test

**Consolidation design at `9df81fb4`, January 1.**
Try the [first open example](collective-language.md#two-tests-for-the-same-interface)
through the same split interaction language. Keep the
[comparison contract](collective-language.md#comparison-contract).
One thread for local proofs alongside the ongoing fleet replay.
Then check the code against a separate allocator, current
clock model and the Lean schedules. Use the same caps per
partition. Price a pin replay separately. Do not change
the device or a driver under replay.

## The missing member

A job needs one of each of k different roles. Anyone can
change role, bid or pass on the next job, unless already
booked. A booking commits **all** the roles or none.
No fallback booking with just one supplier missing.
Consider a mechanic and a pilot when the first flight
also needs a medic. Giving out either of the two jobs
early might ground both flights.

Keep booked people on A. A positive B vote can keep
other people waiting. The obvious design uses one helper
per role. After the ranking, each nonempty role puts
its helper on B. If any helper can speak, stop the
award. With conditional expiry a **single** helper can
instead stay on B as long as there is an unbroken run
of successes. A first failure releases everyone on B,
including that helper. It can then cancel the award.

Try removing the last helper too. Ask for a reusable
operation. Given a set X of people still available and
k membership questions, leave **every** one of X free
if each question has a witness in X. Otherwise put
**all** of X on B. Preserve previous A holds. A later
program can now run or skip a calculation without ever
seeing the answer as data.

## Spending the negative answer

In this operation every vote omits the B renewal marker.
The effective rule on X, with L the subset currently on B,

    if (X − L) meets S, set L ← L ∪ T
    otherwise set L ← ∅.

An immediate consequence is a two-slot gate. Ask S with
everyone listening. Then ask everyone with D listening.
A yes in the first slot forces silence and releases the
entire group in the second. A no restores everyone,
so all of D within X must then wait. Set D to the
sources of another test. That test succeeds exactly if
both conditions held. Iterate for any k, even with
overlapping sets. End with D equal to everybody.
Predict 2k slots, no extra sites.

Can the gate be smaller? Pick a last role P disjoint
from the other roles. Let the first test put P on B
and have the next k−2 tests put nobody on hold. After
this run only P might be held. Ask P with P listening.
Ask P again with everyone listening. Finally ask
everyone with everyone listening. Predict **k+2** for
k ≥ 2, enough even if the first k−1 requirements
overlap. The negative answer from an absent P must
also cancel the job.

Try to prove this is shortest for one person per
role, arbitrary initial subsets, no helpers, A locked
and only B affecting B. Allow any masks and optional
B renewals. On the full roster each voter must have
an opportunity to speak alone before a reset. Test
whether the very first such opportunity can ever do
useful work without an extra slot. Keep this bound
distinct from protocols which do not expose the
reusable intermediate state.

## Using the result

Give each independent ranking its own block of
most-significant-first votes. Listeners in that role
with a zero drop out on a one. Append an ID if only
one person may win a tie. All free people then vote
A. Only bidders listen. Expire B in that very slot.
Try to recover the actual job number for each person
from the final pair of credit balances, including
failures with partial participation. Charge A fillers
for the bids and checks. Find room for a deliberate
silence per live entrant without adding any slots
and check a single misplaced silence.

Compare with independent allocation, a central poll,
additional helpers and an interactive bus. Separate
host work, wire use, edits to bids, chip credits,
clock margins and end-to-end wall time. A rollback
here concerns incomplete **inputs**. No claim of
fault tolerance to a participant disappearing mid-run.

## Turning a condition into the next set of voters

[Screen](../../Pinwheel/Collective/FlowScreen.lean)
reduces that pair of holds to the stated update of L,
for any list of tests. It deliberately ignores bits of
L outside X. The verified contract is stronger than a
global yes or no. On entry, either the first question
is enabled or all of its speakers are already on B.
On exit, *an arbitrary set D* is held on B unless the
entry was enabled and every test succeeded. A caller
can use D to block just the first question of the
next block. [Routes.thenDo](../../Pinwheel/Collective/FlowConjoin.lean)
proves concatenation. A last block with D equal to
everybody gates an entire calculation.

[The pivot proof](../../Pinwheel/Collective/FlowPivot.lean)
works when P is disjoint from every **middle** role.
It may intersect the first role. Write p for whether
P is represented and z for the accumulated answer
before testing P. Right after the first P question,
P is on hold on the condition p ∧ ¬z. The second
P question therefore returns p ∧ ¬(p ∧ ¬z), exactly
p ∧ z. The final slot chooses D. Both `tight` and
`ordinary` give the same contract. Taking several
blocks lets us use the small compiler on part of a
problem, even if no single P works for the whole.
For jobs with disjoint roles take one block.

Local `flow-proof-64..66` and joint import at 66.
The entry phase, credit and physical requirements
are inherited through `Routes.move`. The [prior study
of counting complete teams](collective-teams.md) concerns
a different problem.
Its original file is identical to the version at
`9df81fb4` after separating the filenames in `c6fa58bc`.

## A positive certificate and a sharp bound

Count every B slot. Keep A locked. Allow arbitrary
sources and destinations, optional B renewal, any
A fillers without listeners and any number of enrolled
bidders. Inputs are the initial A holds. The tests
are fixed across those inputs. A successful run
finishes with all initially enrolled people free.

For T slots there is a list of at most T−1 names,
or the empty list with no slots, such that **any
subroster still containing those people succeeds**.
If all k ≥ 2 people are essential, T ≥ k+2. They
need only be essential on this particular subroster.

Here is the certificate argument. Read the successful
path backwards.

* A final run of yes answers could only add holds.
  Since no one finished held, this run started clear
  and its targets were empty on this roster. Every
  subset starting clear would also succeed.
* A no remains a no on any smaller roster with the
  same holds on the remaining people. Spend one
  slot, name nobody. This buys the first spare slot.
* For a yes, name one speaker. Anyone keeping that
  name reproduces the same step on those remaining.
  If the only person left held by this step is the
  selected speaker, the name is unnecessary. Removing
  that person still leaves the same mask on everyone
  else. The empty mask works the same way.

Why a **second** spare slot? A named person already
held at the start costs an extra slot somewhere.
A yes cannot wake that person. A no is needed before
the name can be used. Formally maintain this stronger
length bound together with the ordinary one in the
induction. At a yes where we actually prepend i, some
j different from i is held just afterwards. If the
certificate covers the whole roster it must name j
in the suffix. Apply the stronger bound there.

[The invariant](../../Pinwheel/Collective/FlowCertificate.lean)
and [the proof](../../Pinwheel/Collective/FlowPrice.lean)
use lists. A repeat spends another slot. A [restriction
argument](../../Pinwheel/Collective/FlowCoalition.lean)
applies the same bound with other people disabled at
load. If every role has even **one** possible bidder
who cannot fill any other role, choose just these
representatives. Losing any one must leave someone
held. Hence k+2 is sharp for k disjoint nonempty roles,
and also for some overlapping families. The lower
bound still holds if failure need only hold **one**
person among the remaining people. It says nothing
about an external readout, a helper who is always
there, different representations of the inputs or
a protocol fusing the gate with the following code.

Local builds `flow-proof-67..69`. Joint checks at 69
include `support`, `minimum`, `coalition` and `sharp`.
Only the standard three axioms occur.
