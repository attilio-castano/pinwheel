# The first broken promise

A requester has a private list of requirements.
By rank, test the level of the corresponding
unit in a set of offers. One requirement might
allow levels {1, 4}, another {2, 5, 8}. Each
has a private action bit on failure. What if
only the **first failure** is to decide? Can we
make the ports that pass the entire list eligible
for the next allocation, without sending any
result to a host and back?

The [direct valuation](collective-listeners.md#exactly-the-functions-of-a-direct-listener)
gives an obstruction. On two rows ask for one
exact pair, (1,3). Compare it with (2,2).
Neither the min (1,2) nor the max (2,3) is
that pair. Even the XOR identity fails. It
also fails for any sum of independent row
charges read as parity. Thresholding or looking
up the full sum is a different readout.

## Try changing a single drop bit

Use the [covered sort](collective-assignment.md).
A listener previously only dropped late, on a
selected high. In each comparison the cover is
guaranteed to offer A. Arm the early drop D of
a listener at a particular position. Predict:

* If an earlier selected high was heard, the
  listener is already late. It cannot take D.
  At retirement it comes back.
* Otherwise it enters the early phase. This
  never clears during the sort. It can still
  pay on a drive at that same position. A high
  right there should be too late to save it.
* With one high per level and a final ID bit,
  test any subset of the levels, and arm D at
  that ID bit. If wanted, pay once on a miss.
  This accepts arbitrary products of subsets
  across rows. Missing supply should fail.
  Try count, first failure, prefix length and
  an action bit at once on different ports.
* Preserve the count policy and every supplier
  and ordinary listener readout. Account for
  both clocks of the new port and the drain.
  Then try to consume the resulting live set
  directly on the wire.

## What to prove

For each listener a block should have an
independent summary. Starting live, did it
remain eligible for the next block? How many
relay hits and unused detector credits did it
earn? Entering permanently muted should pay
nothing on either account. Concatenation
should keep the first fees plus the second
fees gated by the first eligibility. Try to
prove the exact algebra for arbitrary per-bit
tests, early stops, offers and empty rows.
Prove the public cover condition and
composition at the contact level. Look for a
sharp upper limit as well as a construction.
What else can one listener do?

## Scope

Use the [same limits](collective-assignment.md#limits).
One Lean thread on the existing duplex semantics
during earlier replays. Use fresh `checkpoint-*`
attempts. For finite checks after those replays,
at most 1.8 million live states and 50 million
transitions or port-ticks per partition, 20
minutes CPU. Include empty, delayed, early,
simultaneous and late cases. Set a separate
digital budget after the first predictions.
Hold comparisons, provider roster, guard
images, public wiring, host clocks and row
positions fixed across paired programs.
Charge separately for an export or a change
of eligible speaker. No candidate or layout
changes.

## A local operation with an absorbing failure

The same duplex packet suffices. A comparison
listener has three Boolean fields. It may drive
A, test B and arm D. These are independent.
[Checkpoint.shield](../../Pinwheel/Collective/CheckpointShield.lean)
keeps the public words and the two fees of
every outside participant fixed. It uses one
comparison cover. The load and retirement
instructions are unchanged. Only comparison
instructions change.

[The local rule](../../Pinwheel/Collective/CheckpointRow.lean)
takes a winning word, all zeros on a blank
round. Reach each comparison until the first
of these events. Include that position in the
driven count.

* **D** at j. Fail, pay no more. j−1 detector
  credits remain unused in that row.
* **Selected one** at j with D clear. Pass
  and wake at retirement. j detector credits
  remain unused.
* Neither. Pass, keep d+1 detector credits.

The first case includes simultaneous events.
A failed port has entered the early phase.
It stays there, without further relay fees or
unused detector credits. The two clocks of
an ordinary listener are recovered by never
arming D. The [summary](../../Pinwheel/Collective/CheckpointResult.lean)
of a block is (pass, paid, unspent). On
concatenation keep the first summary if
it failed. Otherwise carry the second pass
bit and add both fees. This is associative
and has a unit. In general it does not commute.
Even a block that fails may already have paid.

[Checkpoint.account](../../Pinwheel/Collective/CheckpointPacket.lean)
implements this algebra on arbitrary lists of
rows. [Checkpoint.finalState](../../Pinwheel/Collective/CheckpointReading.lean)
gives the actual residual eligibility at the
end, before the clearing slot. At the
[sampled contacts](../../Pinwheel/Collective/CheckpointClock.lean),
decode the two balances R and D′ as in
[assignment](collective-assignment.md).
They equal 1+paid and 1+unspent. The extra
ones come from load. Suppliers keep their
certified results. Sorted prefix and policy
bit are unchanged. Builds `checkpoint-proof-01..08`.

## Price of retaining eligibility

Suppose any subset of n ≥ 2 labels can be kept
eligible in one row. Fix the code. Allow any
test, drive and stop masks. Now drive once
at the first armed stop, if there is one.
The hit is precisely **rejection**. Every
literal zero or one question is therefore
available to the older independent reader.
[Checkpoint.limit](../../Pinwheel/Collective/CheckpointLimit.lean)
gives a lower bound of n+1 positions.

Conversely use n one-hot positions and a
last bit with arbitrary data. Test for the
desired subset, stop on the last bit. This
[attains the bound](../../Pinwheel/Collective/CheckpointSelect.lean).
A missing unit fails. A failure can be made
to pay an arbitrary bit at the stop. A pass
pays zero with these drive choices. No pulse
at a later stop is reachable after failure.

This gives an ordered
[decision list](https://people.csail.mit.edu/rivest/pubs/Riv87b.pdf#page=6)
of private tests, one per winner. The first
failure chooses the output bit. The default
bit at the relay is zero. Is that **all**
that one listener can do with a final charge
promised to be zero or one? Test this on
independent labels, fixed row order, arbitrary
mask changes across rows, no hidden observation
of the detector clock or final eligibility.
Then try consuming the membership itself
[in two different ways](collective-rectangles.md).

## Normal form

**Yes, for independent rows.** Give each row
any encoding of its own label. Require the
total charge after load to belong to {0,1}
for every independent sequence of labels.
[Checkpoint.exactForm](../../Pinwheel/Collective/CheckpointNormal.lean)
says it is a decision list of the stated form.

The reason is local. Every rejection in a
particular row [costs exactly the same](../../Pinwheel/Collective/CheckpointFailure.lean).
All tests missed until D, so the drives through
D are the same. If any continuation can pay a
positive fee after a pass, **every** passing
input to this row must pay zero. Otherwise
the total could exceed one. Record the common
rejection bit and continue on passes. If no
continuation can contribute, the current row
alone decides and the rest can be silent.

[Checkpoint.decision](../../Pinwheel/Collective/CheckpointDecision.lean)
compiles any such list, with one high per
label and a final contact of arbitrary value.
Eligibility also tells whether every row
passed. The necessity argument uses the full
Cartesian product, so does not automatically
cover correlated winning levels. The masks
work on correlated inputs too.

[The separating pair](../../Pinwheel/Collective/CheckpointCorner.lean)
needs only three levels and two winners. In the
first row require level 1 and charge zero on
failure. In the second require anything except
level 3 and charge one on failure. The **only**
charge is then for (1,3). Distinguish equal
levels with a one-bit ID, 1 on the earlier
entry. This realizes even the (2,2) witness
in the valuation obstruction. A nonlinear
decoder might detect the pair by checking
two independent votes summed to two. Here
the literal pulse is available to add or
consume directly. Builds `checkpoint-proof-09..14`.

### Offer the survivors again

Append static groups of offers after the last
retirement. Keep both markers, arm neither drop.
Let **only** eligible listeners speak on A.
Price one such offer to its own relay. Expect
the detector to continue charging the failed
listeners and none of the survivors. Work out
the exact correction to the two balances.
Require the same old raw start time, a longer
fixed program and new drain times. Program
the meter with the empty mask throughout the
original N slots and select A only in these
groups. Then the address should be N plus
the number of nonempty groups. This moves
the meter edge three positions later on the
two-row example than counting only comparison
slots in the prefix. It lets a fixed suffix
consume the state of any suitable prefix,
without understanding its format. Check this
on the same digital model and limits. Try to
connect it to the [group calculations](collective-rectangles.md)
and recover private results as well.

### Composition through the meter

[Checkpoint.localBook](../../Pinwheel/Collective/CheckpointCompiler.lean)
assembles all the questions along fixed columns.
[Checkpoint.invoke](../../Pinwheel/Collective/CheckpointSurvivors.lean)
implements the offer plan from the pass bits.
It permits overlapping groups. No resulting
pass bit needs to travel back to a controller.
With m groups and N earlier slots, the new
length is N+m. Use that length for both guard
budgets, drain offsets and the meter. Read
the policy at N plus the number of groups
having at least one eligible speaker.

[The composition law](../../Pinwheel/Collective/CheckpointConsume.lean)
actually accepts **any** duplex prefix. The
groups consult the set of live participants
at its end. Keeping the markers
[preserves that set](../../Pinwheel/Collective/CheckpointExport.lean)
even though a muted guard can change phase.
The consequences for both private charges
are [exact](../../Pinwheel/Collective/CheckpointSurcharge.lean).
Each live port adds the number of groups to
which it belongs to R and m to D′. Muted ports
add zero to both. In particular one can arrange
identical export memberships and recover the
old fees if one also knows who passed. The two
[public clock contacts](../../Pinwheel/Collective/CheckpointCount.lean)
and marker jitter contract are inherited from
the original schedule. Builds
`checkpoint-proof-15..20`.

### Can the suppliers still read their own answers?

The suffix surcharge depends on who is live.
A supplier outside the first k gets m more
detector credits and no relay fees when
silent. Subtracting m only on *those* ports
would require knowing the result. Test a
one-slot remedy when there could be any such
port. Make the cover alone speak A once. Keep
all listeners silent and preserving both
phases. Arm D on **every** supplier. Predict
the pre-export R and D′ then survive unchanged
on all suppliers whether or not we ask about
a prefix, disable a port or clip the order.
A passing listener gets one extra unused
credit. Count the additional slot when k is
less than the number of installed providers,
even on a sparse roster. Compare against
omitting that slot. Test if the two raw
balances alone can ever be ambiguous with it
omitted. Use the existing small-check limits.

### A real ambiguity

Port 000 asks its own rank among keys with
prefix 00. Three rounds, installed providers
000, 001, 010, 011, 111. Include a listener
that always passes, then one export slot
in which that listener speaks. RX says yes.
Only the private enables elsewhere change.

| Active in decimal | Answer | Earlier (R,D′) | With silent export | With cover pulse then export |
| --- | ---: | --- | --- | --- |
| 0,1 | 2 | 6,7 | 6,7 | 6,7 |
| 0,2,3,7 | 1 | 6,6 | 6,7 | 6,6 |

In `checkpoint-seal-01` the ambiguous raw
fetch dates coincide at 216 and 338. Thus
no decoder at that port taking only its
local data, these dates and the policy bit
can succeed. The publicly visible orders
differ. In the larger roster port 000 is
still live at the last retirement.

[The additional slot](../../Pinwheel/Collective/CheckpointSeal.lean)
puts every provider in a muted phase. It
[keeps R and D′](../../Pinwheel/Collective/CheckpointProtected.lean)
unchanged and charges that live listener
one more unused detector credit.
[The vote](../../Pinwheel/Collective/CheckpointReuse.lean)
still takes place on the same packet.
Local builds `checkpoint-proof-21..23`.
[The compiler](../../scripts/collective/checkpoints.py)
includes the pulse if needed. With at least
as many rounds as providers, all active
providers have already retired. No extra
slot is then scheduled.

What if only ranks matter? A second side
is available when the meter uses just the
early vote. Have **any surviving suppliers
offer late** in every group. R and D′ should
both increase by m on those ports. Predict
the rank difference is unchanged. Price
this change in public information and rule
out any pollution of the early readout.
Use the same comparison and bounds.

[The spare side](collective-coincidence.md#a-spare-contact-pays-for-every-suppliers-rank)
does preserve the ranks. It also reports whether
anyone is left waiting. Choose that remedy if
this information may be public. Otherwise the
fixed cover pulse preserves both charges while
leaving both votes free for new questions.

## The index of the failure at each requester

Ask for the first failed position as well as
a live output. All the early comparisons have
a cover. Drive at the **first** comparison of
every reached row and at no other comparison.
Schedule one vote for each requester at the
end. Predict R−1 is the index of the first
failure (one-based), or k+1 on success.
One relay date alone should tell these apart
even when the public group still has another
survivor. Try the late backup program and the
sealed program, holding private asks and the
contingent early vote fixed.

With the same dimensions, change only the
availability of a lower supply which cannot
make the first k. Expect a change of the
policy bit without any change of the public
winning words, listener dates or requester
votes on A. Try the same availability edit
with the ordinary policy. Test analogues with
a repeated unit and with a distinct ID. Count
both the added slot and all the scheduled
votes. Retain cases outside the guarantee.

Under [the existing limits](#scope) check
all one-row programs at widths through three,
all 8-key subsets and horizons up to eight
with repeated keys, all prefix ranks and a
mix of rank tables. Check every pair of tests
on two three-position rows. Record each
finite partition independently. Verify the
stronger interface in Lean as well. Use
`checkpoint-*` attempts.

### Dispatch case

Use eight ordered jobs, four grades, two IDs
per grade, plus a ninth offer below them.
Install eight groups of four plans. Each plan
specifies exact grades for two ranks and
requires all eight positions staffed. Make
the second exact requirement range over all
four grades in each group. The first four
groups accept one plan apiece, the others
none. Threshold at four groups. Select both
contacts in each of eight slots. Expect
the ninth unit to turn all four approvals
on only if it has its own ID.

[Cases](../../scripts/collective/checkpoint_trials.py)
also use A alone with the backup exposed,
then a seal with no backup exposed, plus the
earlier ambiguity on the tiny roster with
all three readouts. Include one disabling
bit edit and keep every requester's code
fixed. The dispatch installation should need
43 ports in all, 135 devices and 65 slots,
one slot more if sealed. Count 32 listener
and 72 supplier offers in the backup suffix.
These are alternative schedules for the same
jobs. Approval of four alternatives does
not permit allocating the units four times.

### One actual date suffices

[Mark](../../Pinwheel/Collective/CheckpointMark.lean)
each nonempty row at its first comparison.
Replace all its other drives with silence.
It earns one relay hit while preserving pass
and unused credits. Earlier rejection means
the row is never entered. A **single**
scheduled poll earns one additional hit on
success. [Subtract the load](../../Pinwheel/Collective/CheckpointIndex.lean).
The result is

    1 + length of the longest initial run of passes.

This is one-based, with k+1 for success and
one for success on the empty list. A second
mode clears all row drives and retains the
same scheduled poll. Its answer is the Boolean
conjunction of the passes. The one hit on
success comes from that poll. The two modes
can run [side by side](../../Pinwheel/Collective/CheckpointDrive.lean)
without changing which questions pass.

[Checkpoint.diagnostic](../../Pinwheel/Collective/CheckpointFetch.lean)
gives the relay fetch time and its inverse.
With N slots before clearing, T the start
of drain and j the result, the time is
T+4(N−1−j)+4. Read j with just this date,
N and T. [This covers](../../Pinwheel/Collective/CheckpointPrivate.lean)
either supplier remedy, any selection mask
and either contact. The meter need not care
about the port's group. The tests are
[local choices](../../Pinwheel/Collective/CheckpointDiagnosis.lean).
No prefix marks are needed on other ports.
The different relay dates can alter the
drain wave, so this is local decoding, with
no claim of secrecy. Builds
`checkpoint-proof-24..29`.

### First experiments

`checkpoint-tests-01` ran the initial five
tests at `3f9690e4`. At `4199209e`,
`checkpoint-unit-01` passed all 16 checkpoint,
rectangle and shared flag tests. Run
`PYTHONPATH=scripts python3.12 -B -m collective.checkpoint_trials NAME`.
Local logs under `build/collective/checkpoint-NAME-01`.

| Name | Checks | Port transitions or ticks |
| --- | ---: | ---: |
| rows | 4,954 | 29,544 |
| orders | 184,320 | 6,043,392 |
| pairs | 7,680 | 104,520 |
| pulses | 13 | 566,384 |

There is a correction to the dispatch prediction.
9 providers + 32 requesters + cover is **42**
ports, hence 132 devices. All the behavioral
predictions hold. With the late reserve, the
policy changes from zero at 1,027 to one at
1,043 relative to the raw origin. A repeated
unit with no new ID gives zero at 1,027. Either
ordinary program reads one both times, at 1,043
when exposing the backup and 1,059 with the
seal. Every requester's two dates stay put
within each pair. Three of the first four
matching groups could be identified by finding
the 9 among the first twelve relay results.
The fourth is the 9 at requester 13, one-based.

### Pin budget

Run [checkpoint_ranks and checkpoint_dispatch](../../scripts/collective/checkpoint_pins.py)
with the joined simultaneous driver at a clean
commit. Budget 5.6 million source edges total
under the [usual replay rules](collective-arbitration.md#replay-decision).
Require all 13 raw outcomes, full contact
checks, identical 32 requester diagnoses per
pair, the one enable edit on port 8, and
an address change of four only with the reserve
requirement. Schedule digital replay separately.

### The ninth vehicle

At clean `d04a6dc9` the joined source pilot
`checkpoint-source-01` used 4,799,831 edges.
All fields of the raw cases agree, accounting
for the 350-clock origin and separate release
time. The dispatch costs 1,065 commands,
262,140 aggregate fast service clocks, 23,777
TX bits and 3,683 elapsed slow clocks. The
ninth vehicle's single input bit changes RX
from zero at 1,377 to one at 1,393. No other
response data changed. All eight winning words
and all 32 individual diagnoses stayed put.
A repeated key left the answer at zero.

The sealed program spent the same command
and service counts, with 24,134 TX bits and
3,711 elapsed clocks. It returns one at
1,409 in both cases while masking the late
answer. See the [combined replay](collective-rectangles.md#panel-replay)
for the next check.

The [combined result](collective-rectangles.md#panel-result)
matches these diagnoses, individual controls,
service costs and public outcomes on both RTL
and gate models, including the ninth vehicle.
