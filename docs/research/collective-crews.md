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

## A second use for the very same gate

The marker can be omitted even when everyone
listens. Keep the initial roster X on the permanent
channel. Encode an additional bit a as everybody
in X free (one) or everybody in X on B (zero).
No one outside X may speak. For X nonempty
try the action with S offering B and everybody
listening on B, with no B renewal. Expect

    a ← ¬a ∨ (S disjoint from X).

For S equal to the whole roster this would be
an unconditional inversion. Invert just before
testing S to write a one on disjointness and
otherwise retain a. In the coordinates z = ¬X
these should be *exactly* the two instructions
of [the reference program](collective-polarity.md).
Can the previous compiler and its proof be
used verbatim? Charge the change of encoding.
On the empty roster no difference in a can
be represented. Can we still read an arbitrary
predicate and restore the input, or hand control
of a following calculation to that predicate?

Try to separate computing a bit from **reversibly
updating** one. Demand a permutation of a on
every nonempty X with the same schedule.
On a singleton each step must be injective.
An omitted marker should force self-voting
and self-listening on every singleton. A kept
marker should forbid both at once. Test whether
the parity of the omissions determines the
permutation on every X, even with intermediate
masks that hold just some people. Contrast
one guaranteed helper, two guaranteed helpers,
or two copies of the same input. Also test what
happens if conditional expiry is removed and
only explicit unconditional releases remain.

Finally use this mechanism to target a single
input row. Test for every member present and
nobody outside that row. Only on success remove
any selected people using A. Process the rows in
order of increasing inclusion. Could the
[old permanent-channel result](collective-language.md#a-forbidden-pair-regardless-of-the-number-of-helpers)
hold with **no workspace at all**? Keep the
same proof, finite search and clock budgets.
Record failed attempts. Do not add new devices.

## Executing the booking

[Screen.guarded](../../Pinwheel/Collective/FlowGuard.lean)
gives an if statement. Inside the conditional, keep
both markers. If blocked, no one can offer, listen
successfully or leave a hold. A final A award expires
B and restores everyone who was enrolled. Otherwise
the body runs from the original roster and the same
A slot retires the listeners who are still free.
Both branches cost exactly the same number of slots.
An unguarded expiry inside the body breaks this rule.

Give a job a [list of races](../../Pinwheel/Collective/FlowJob.lean),
one per role, at least two roles. Each contains a voter
mask and one high-bit mask per comparison. The masks
may all be private projections of independent inputs.
Require disjoint voters across roles of one job.
A runner may sit out. Guard all the races with the
pivot compiler. Use the ordinary [ranking proof](../../Pinwheel/Collective/FlowRank.lean)
and the same [digit](../../Pinwheel/Collective/StandingsDigit.lean)
as for repeated rankings. The bid widths can differ
and an empty bid is a tie. All ready ports offer A
at the end, even those sitting out. Only entrants
accept an award.

[The role theorem](../../Pinwheel/Collective/FlowRoles.lean)
says i wins iff all roles have some available voter,
i is available and no available contestant in i's
role has a higher key. Each role has a winner on
success, unique with distinct keys. Otherwise **no**
one wins. The last A vote equals success even if
all people are already busy or there are no bidders.
All sites not awarded or previously out are ready
for the next job.

    slots per job = k + 3 + sum of the bid widths.

One setup slot for a chain, including a private
eligibility bit at each site. No setup in between.
`flow-proof-70..73`, joint import and axiom checks
at 73 include `guarded`, `transition`, `duration`,
`announces`, `staffed`, `top` and `unique`.

## Two clocks for an assignment and one bit for the fleet

[Fee](../../Pinwheel/Collective/FlowFee.lean) puts the
existing [silence law](../../Pinwheel/Collective/StandingsSilence.lean)
at the composition boundary. For each participant

    offers + holds + voluntary silences + free at end
      = slots + free at entry.

It counts silence only when free to offer. Values
add across `Moves`, even through a timed block.
The ordinary readout of a program of N slots from
all free gives two balances r and d excluding the
drain reserve. They are obtained by subtracting
the respective fixed offsets and dividing by 4
and 12. [The dispatch decoder](../../Pinwheel/Collective/OpportunityProgram.lean)
r+d+1−N returns voluntary silences plus final freedom.
Use the actual scheduled N. The last blank is extra.

Give a person outside the first role a silence on
the first check. If in the first role, offer there.
Stay silent instead on the **first of the two P
checks**. At most P can be held among the entrants
at this point and the roles are disjoint. Pay on A
at every other available opportunity without a B
offer. [Entry](../../Pinwheel/Collective/FlowEntry.lean)
proves exactly one voluntary silence per job
entered. This works on every failure path.

[Ticket](../../Pinwheel/Collective/FlowRoster.lean)
then means zero if initially disabled, j if booked
on job j (one-based), or number of jobs plus one if
still available at the end. The person can recover
the assigned role from their own program. No
per-job decoder runs during the interaction.
[Booking](../../Pinwheel/Collective/FlowBooking.lean)
also gives an arbitrary policy bit from the meter
at address N minus the number of failures.
`Crew.device` proves these results together for
an arbitrary sequence of jobs under the existing
`Given`, `Clear`, `Still`, `CounterAt` and `Policy`
hypotheses. This includes the accepted readout
slips. A clock implementation must still meet all
of those premises. Builds `flow-proof-74..77`,
joint import and axiom checks at 77.

### Checks planned after the fleet

Use exhaustive small jobs with failures at either
end, still tied and untied awards and repeated
attempts. Compare with direct maxima per group.
Use the [clock model](../../scripts/collective/duplex_raw.py)
on examples with mixed roles, one missed silence
and an early activation after expiry. For the
lower bound, breadth first search all available
and inactive subsets, including masks outside
the enrolled population. Cap at three people
or the comparison limits, whichever binds first.
Price any connected replay separately.

[Blocks](../../scripts/collective/flow_screen.py)
can be mixed. `require_all` puts a chosen subset
on hold on failure. `guarded` uses everyone,
checks the body for premature expiry, and closes
with a specified award mask. [Jobs](../../scripts/collective/flow_crews.py)
supply the masks and issue tickets. `by_id` adds
an explicit tie-breaker to every key and charges
the extra digits for every role.
[Checks](../../test/test_collective_flow_crews.py)
also compare the shortest lengths at two and
three sites with enumeration from scratch.

## Two physical meanings of one program

[Screen.transfer](../../Pinwheel/Collective/FlowFlag.lean)
takes the *same* list of `Polarity.Selection` as
[the relative register](collective-polarity.md).
The transition function and the table proof are shared.
Set z = ¬X in this implementation. An empty selection
(`none`) inverts a. A selection K (`some K`) inverts
a and then has just K offer B to everyone without a
renewal marker. Thus

    a ← a ∨ (X ∩ K = ∅) = a ∨ (K ⊆ z).

This includes K empty, an unconditional write of one.
Here a is permission for the whole roster X to speak
or for none of it to speak. Individual memberships
are intact throughout on A. The flag can gate the
same body of votes as the crew checks. One or two
slots per selection and n sites for n data bits.
On the relative register, three slots and n+2 sites,
but the two states of the flag are always distinct.
A zero flag here permits no voter. The corresponding
polarity there can still drive data-dependent votes.
Choose a representation according to the **next**
interaction.

On the empty X the two flags here are the same
physical state. A gated calculation among X has
no one to run it anyway. To return **any** f(X),
compile f(X) XOR f(∅). Ask whether anyone can
speak and use a final table with f(∅) at the no
address and its inverse at yes. Restore the register
by releasing B after that question. [Screen.device](../../Pinwheel/Collective/FlowFlagRead.lean)
verifies the RX bit and restored membership for
n positive including the empty X. At most
3·2ⁿ+4 slots including load, question and restore.
Same guard and meter assumptions as before.
`flow-proof-78..79` and joint check at 79.

### Can a veto be free?

Try mixing in a set of objectors on the first P
question, provided they are outside P. On a veto
there will be a yes even if P is fully held.
Thus P should always be held just before its last
vote if there is an objection. Test this even when
the objection overlaps earlier positive requirements.
Can the very same pivot check isolate a precise
input in k+2 slots, regardless of the size of the
forbidden set? Try matching the lower bound by
restricting back to the required people.

## Any membership reduction with no extra sites

[Screen.veto](../../Pinwheel/Collective/FlowVeto.lean)
checks both the positive requirements and **absence**
of any member of a veto set disjoint from P.
Just let objectors offer on the first P question.
An objection arriving when P is held keeps P held.
One arriving when P is free puts P on hold.
The second P question can now succeed only if
all checks passed. A single role P needs just
the test from objectors to P followed by the
last two questions, three slots.

Take a nonempty target X of k people. Require
every single member. Let every outsider veto.
[Exact match](../../Pinwheel/Collective/FlowExact.lean)
costs k+2 and needs no helper, optimal for k ≥ 2
by the coalition argument. A single final A award
can remove **any** subset on this exact match.
An empty target can be skipped. There is nothing
to remove. The fixed compiler instead uses two slots
there for uniformity.

This resolves the workspace question. For n bits on
exactly n sites, keeping A permanent gives *precisely*
all maps F with F(X) ⊆ X. No monotonicity required.
Visit potential inputs in any order where strict
subsets come earlier. On each exact match X leave
just F(X). The changed state can never match a
later row. [Screen.no_helpers](../../Pinwheel/Collective/FlowRemove.lean)
proves both directions. At most (n+3)·2ⁿ slots.
For a single sparse edit it can take just k+3.
For instance, remove a surplus third vehicle only
if these three are present and no other vehicle
is available. Six slots regardless of fleet size.

Local `flow-proof-80..82`, joint import and
standard axiom check at 82. Next ask what happens
on [letting A expire](collective-core.md).

## Executable checks after the fleet

At `a0cd59fd`, `language-unit-08` (90 tests, 7.809 s)
includes [the allocator](../../test/test_collective_flow_crews.py)
and [screen and register tests](../../test/test_collective_flow_four.py).
The independent shortest-path search confirms four and
five slots for two and three required singletons. The
small route, bid, ticket, withdrawal, veto, exact-match,
deletion and polarity checks passed. In the ticket
damage case altering one filler leaves the public
answers **and** the RX decision untouched, but one
private receipt changes. In the missed expiry case
the RX answer itself differs. These use the independent
raw clock model. Connected pin replay is separate.
