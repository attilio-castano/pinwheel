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
