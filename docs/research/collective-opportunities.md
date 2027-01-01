# When listening qualifies you to speak

Imagine dispatching vehicles to a sequence of jobs.
Each has its own score on **each** job. Take the
best available one, only if it exceeds that job's
fallback. The winning vehicle is busy from then on.
A vehicle can be eligible only if earlier suppliers
meet some of its own conditions. Give each vehicle
its own assignment or the exact prerequisite that
failed. Ask the dispatcher for just one bit, say
whether every job used the fleet. Change the
offers and requirements without changing the wiring,
packet lengths or the chip programs.

The [checkpoint](collective-checkpoints.md) retains
a pass as the right to make a final offer. Can that
right instead make a port into a competitor in the
[next ranking](collective-standings.md)? How many
consecutive changes of role can a port manage before
time ceases to identify what happened to it?

## A language to try

One load with a private enable per port. Then
any sequence of rows, with arbitrary positive
comparison widths. Each active port privately
takes exactly one role on each row.

* **Compete** with a bit string containing at
  least one zero. As in ranking, use B on ones.
  Offer A on every zero except the first, and
  drop late on B at zeros. Offer and drop on A
  at retirement. All tied maxima finish there.
  Make names part of the key for scarce units.
* **Require** any high in a chosen set of
  comparisons strictly before the final one.
  Use the late drop there and the early drop
  on the last comparison. Remain silent at
  the first comparison and at retirement.
  Offer A at all other comparisons. Missing
  words fail.
* **Wait** by offering A on all comparisons,
  staying silent at retirement and ignoring
  both answers.

Use a fixed cover which always waits, or prove
when it can be omitted. Keep both markers in
comparisons and just the early one at retirement.
No reset, new load or movement of answers between
rows. Losers and successful listeners return for
the next row. Failure and victory are permanent.
An empty contest gives no winning word. The
meter can test the public word and presence flag
bit by bit. Charge a slot for every comparison
and retirement, including padding, IDs and any
stop bit.

**Prediction.** Every port gets exactly one
silence per row it enters while live. A competing
port cannot lose before its own first zero. A
listener that passes cannot be live at retirement.
A failure goes out on the final comparison. A
waiting port is always free at retirement.
[The balance law](../../Pinwheel/Collective/StandingsSilence.lean)
would then give, from just the final pair of dates,

    D′ + 1 − R = 0                disabled at load
                  j                finished at row j
                  number of rows+1  still available.

The port knows whether it was competing or
checking at j. Can this same rule give an
unambiguous local explanation for every
composition? Try changes to just one silence,
including legal words that lose the zero, and
look for incorrect local outcomes with a
perfect public answer.

## Cost to ask even a one-bit question

n vehicles hold an arbitrary table of m private
scores of s bits each. Give the dispatcher the
invitation and one independent reserve per job.
Reserve prices win ties. Consider the decision
**did any vehicle get work?** In one fixed message
about the scores, even to a decoder holding all
dispatcher data, predict n·m·s bits in the worst
case. Invite just one vehicle and raise all but
one reserve to the maximum. Vary the remaining
reserve to compare any single entry to a threshold.
The same test applies to one batch of simultaneous
OR encodings. Try to beat this even charging
strobes, the cold boot and the tail. Also count
private bits, devices, host ports and total service.
An interactive dispatcher can announce its choices,
so this comparison depends on the stated restriction.

Avoid a long invitation by splitting each vehicle
ID into digits. Publish an arbitrary subset of each
digit alphabet in a separate winning word. Require
a high at the vehicle's digit. Their intersection
can select everyone, any singleton or a product of
subsets. Use separate, preprogrammed publishers
and reserve ports. A job compares score, reserve
flag and ID in order. Every vehicle has a zero
flag. Every reserve has an all-zero ID. Try
replacing one of the reservations with a real
assignment by changing one data bit. Earlier
awards should change later competition.

## Limits

Start from `091f4229`. Use the current
[experiment limits](collective-rectangles.md#plan-and-limits)
and one Lean thread. Try arbitrary compositions in
the proof. Check small tapes against an independent
event interpreter and the actual slot and raw
semantics. Search parameters using dimension and
cost formulas before a connected test. Cap each
finite partition at 1.8 million live cases, 50
million transitions or raw port ticks and 20 CPU
minutes. Use fresh `opportunity-*` attempts and a
separate budget before any new pin replay. Retain
failures. Keep the chip and candidate unchanged.

## One accounting rule for three roles

[Opportunity.finish](../../Pinwheel/Collective/OpportunityRound.lean)
gives the cost and next eligibility of **each**
port other than the designated cover. A reached
row costs exactly one silence. A missed row costs
zero. The hypotheses are local. Bids need one
zero somewhere, listeners need a mask one bit
shorter than the word. Keep the cover enabled
and idle. Even a width-zero row works if everyone
waits. The permanent cover can represent several
copies.

For a bid, compare the ordinary ranking program.
Substituting the listeners leaves both balances
and the next state of every bidder unchanged.
The telescope recovers its exact silence count.
For a requirement, if a high first arrives on
test j, there are j−1 offers and j unused
detector credits on the whole row. If it never
arrives there are d−1 offers and d−1 unused
credits, ending muted. This also accounts for
the tie at the final position. A waiting listener
makes d offers and keeps d+1 unused credits.
Only the eligibility and the silence count need
to pass through the interface to the next row.

`Opportunity.announces` gives both public answers
for every comparison and the existence flag at
retirement. `Opportunity.Ready.next` returns
the initial-state contract for the next row.
Local build `opportunity-proof-01`. Next apply
these laws to a variable number of rows, a single
load, meter and final pair of clock readings.

## Program composition

Let P have length N(P) in slots, without load
or clearing. Let L(P,a) be the set of live ports
after starting from a. Write F(P,a,i) for the
index at i with the convention above. Include
the starting eligibility itself when reading
the empty program. Use concatenation PQ and
put b = L(P,a).

    N(PQ) = N(P) + N(Q)
    L(PQ,a) = L(Q,b)
    log(PQ,a) = log(P,a) ++ log(Q,b)
    F(PQ,a,i) + [i in b] = F(P,a,i) + F(Q,b,i)

The subtraction corrects counting the live
boundary twice. No billing for a blank or
forwarding a roster from the outside.
[Opportunity.compose](../../Pinwheel/Collective/OpportunityProgram.lean)
proves all four laws and concatenation of
the actual instructions. The hypotheses on
individual roles can be checked independently
of which ports survive.

`Opportunity.meanings` gives all three
converses. In particular a result j in the
interior means exactly that the prefix of
length j−1 retained the port and row j
ended it. No later row can alter that event.
`Opportunity.physical` connects every receipt
except the dedicated cover, the entire paired
log and a policy sample to the same guarded
execution. Read the stopping dates as above
with N = 1 + N(P) including load, then use

    (R′ + D′ + 1) − N = F(P,a,i).

Subtract **after** adding the one. In natural
arithmetic the other order gives a wrong result
for disabled ports. The RX address counts rows
of the *contact schedule* satisfying the chosen
mask, one test per slot. The proof permits any
such mask. The original exact contact and drain
conditions, supplied installed programs and
meter and table timing are premises. It supplies
neither an electrical fan-out guarantee nor
a proof that a particular host emitted those
programs. Build `opportunity-proof-02`. Direct
axiom checks of all three theorems report at
most propext, Classical.choice and Quot.sound.

## Does asking about the last job price the entire table?

A dispatcher with just one yes/no output may
care only about **the last vacancy**. A direct
threshold query there would price just one
column. But earlier work consumes staff.
Try using the *absence* of a bidder at the last
job to test any earlier price.

Give the controller at each job three options.

* Hold it vacant by setting a reserve too high
  for any bidder.
* Prebook outside staff, filling just that job
  and taking no participating vehicle.
* Compare against any reserve, down to admitting
  every offer. An award removes the best invited
  bidder still available. Ties go to the larger
  ID. A bidder can work only once.

A reserve r ∈ [0,2^s] admits exactly scores at
least r. Give a bidder with score x the binary
fields (x+1, 0, ID). Give the reserve (r, 1, 0).
Give a booking (2^s, 0, all ones), above all
bidders since the last ID is reserved. The middle
bit is vacancy. Every word has a zero if IDs have
positive width. Use one static fallback port per
job in all three cases.

Take **any** function f of the ordered occupancy
bits. A position is sensitive if toggling it can
ever change f. Let L be the last such position,
one-based, or zero for a constant. Predict an
**exact** price of n·L·s for a fixed score message
to a dispatcher who knows all the other inputs,
even with arbitrary joint processing of all
scores and a single output bit.

1. For a sensitive column, invite only i. Set
   every other job to a booking or vacancy
   realizing a sensitive context. Use the
   column's reserve as the threshold.
2. For an earlier **insensitive** column, use
   the same threshold there. Make L open.
   Set each other bit to a sensitive context
   for L. If and only if the threshold fails,
   i can now work at L. The changed earlier
   occupancy itself is irrelevant.
3. Transmit only the prefix ending at L for
   the upper bound. No later action can affect
   an earlier assignment.

Test this in Lean and against full small tables
using the same limits. The chip need only run
the last-bit test or a fixed policy of selected
contacts. A policy of an arbitrary ordered vector
is an additional decoding resource for the
comparison theorem. The prescribed upper bound
is for the fixed-message model. Compare
interactive communication separately.

## How short can the invitation be?

Require only the ability to invite everyone
and to isolate each participant individually.
Let u be the number of usable comparison bits
in a qualification row. The last comparison
and retirement cost two more. A passing check
has a witness letter among u positions. Waiting
has the wildcard 0. If everyone must check on
every row this immediately gives a product of
the widths u. **Optional** checks lead to a
different object.

For every participant's singleton invitation
record one witness per check and zero for each
wait. If x's witnesses are contained in y's
in all non-wait positions, x would pass y's
invitation. The signatures must be an antichain
in the product of stars with one bottom and
u incomparable leaves. Conversely let everyone
check exactly their letters or wait at wildcards.
Publish just the selected signature's letters.
All highs invite everyone. This identifies
capacity with the width of this poset.

The natural prediction is the largest coefficient
of the product of (1+uX) over the rows. This
is a known property of
[star products, Engel, Sperner Theory](https://www.cambridge.org/core/books/abs/sperner-theory/macaulay-posets/58D60B61C4CF0C633C56FF35BAB8D0EC).
Seek a direct proof and an actual compiler.
Do equal-size rows still optimize capacity for
a given number of slots? The values u = 4
without waits and u = 3 with waits look especially
promising. Check exact prices before rounding.
This question restricts bidders to waiting or
using one positive checkpoint on each invitation
row. It allows arbitrary preprocessing at the
dispatcher. No budget for a new device.

## Exact one-message price

**n·s bits per earlier job, even if only
the last vacancy matters.** The
[queue model](../../Pinwheel/Collective/DispatchQueue.lean)
takes an arbitrary score for every vehicle
and job. The maximum rule orders score first,
then ID. A booking occupies a job permanently,
with no local vehicle. The score entries for
later jobs may have no relation to earlier
ones. Each invitation and reserve schedule is
independent of that table.

`Dispatch.last_iff` shows that the last
sensitive position is precisely the least prefix
length on which the answer depends. Zero means
a constant. `visible` and `score` give the two
probes above, including a test at an *irrelevant*
column by depletion. Thus two different table
prefixes cannot have the same message. This is
for exact deterministic computation. The
decoder need only work for a singleton
invitation. It can know which vehicle was
invited, every reserve and every booking.

[Fixed.lower](../../Pinwheel/Collective/DispatchFixed.lean)
prices the whole prefix by an injection, while
`enough` transmits that prefix and supports
**any** invited set. For just the last job,
`vacancy` proves the full price even forbidding
all prebookings. Close all the unused jobs
with unaffordable reserves. For the fixed-batch
OR comparison give the receiver the OR of
just the score-side words. It can reconstruct
the other contributions itself (`batch`).
No claim for randomized error, correlated scores
or an encoder that already saw the invitation.

Local builds `dispatch-proof-01..02`.
`last_iff`, `Fixed.lower`, `enough` and
`vacancy` have only propext, Classical.choice
and Quot.sound as axioms. The model of the job
queue and the semantics of the rounds are
separate so far. Check their agreement too.

### What about interactive communication?

For the last-job policy, isolate one vehicle.
Each of the first m−1 positions must reject it
and the last must accept it. This is a conjunction
of m inequalities with one facing the other way.
For each sequence of s-bit scores let the reserves
be one greater than each earlier score, then
exactly the final score. All diagonal answers
should be yes. Two different strings cannot
also give yes for *both* cross combinations.
Try to prove a worst-case m·s-bit bound on
interactive binary conversations and a bound
of 3^d ≥ 2^(m·s) for d adaptive ORs between
the two sides. Include arbitrary termination
and a local decoder. Compare to a public
interactive procedure revealing the invitation,
reserves and a final bit, with all vehicle
scores available jointly. Charge the cost
of exposing that information. Use the existing
limits.

### Price the invitation too

Strengthen the diagonal argument before testing.
For a singleton invitation make all other
vehicles maximally likely to be used early
and minimally competitive at the last job.
Such an extreme profile fails every other
profile's diagonal test. Include it once.
This predicts

    (1+w)^d ≥ 1 + n·(2^(s·m) − 1).

Here w = 1 for a conversation, w = 2 for
one OR per step on a two-party cut. At n a
positive power of two and s·m positive, check
whether the interactive serial cost is exactly
log₂(n)+s·m. Charge the choice of the singleton.
This comparison only requires the answer at the
dispatcher. It lets one processor see the entire
score table. Does the same lower bound apply to
a distributed score side?

For arbitrary invitation subsets, instead use
**vacancy** examples. Give the first m−1 tasks
separate vehicles, each with a positive score
only at its own task and the last. Add another
vehicle for the last job alone. Set prices so
all early jobs just succeed and the last just
fails. Anyone left behind by a higher reserve
can fill the last job. Of the other n−m vehicles,
make the invited ones unable to fill anything
and the excluded ones able to fill the last
job. This could force

    (1+w)^d ≥ 2^(n−m) · (2^s−1)^m.

The condition m ≤ n and the reserve endpoints
matter. Check this separately. Price an
interactive upper bound with joint score-side
processing and a final local answer. The
one-batch, serial and OR counts are different
units. Keep the same limits for these tests.

## A tight interactive price

Let the dispatcher invite one vehicle from
n ≥ 1. No prebooking. The score side may use
all n rows together. The other side knows the
name, all reserves and the whole public
conversation. It must return the last occupancy
bit. Either side can use arbitrary local
computation **after each observation**.

[Dispatch.singleton_cost](../../Pinwheel/Collective/DispatchSingleton.lean)
proves the proposed bound. The [count](../../Pinwheel/Collective/DispatchDialogue.lean)
uses the terminal paths of the existing binary
conversation model. If two diagonal inputs use
the same path, both crosses give the same result
at the dispatcher. Splitting a joint OR into
two questions with one shared positive branch
allows at most three times as many paths per
step. No party learns which branch of the
split was taken. The protocol only observes
the OR.

Take every possible m-score vector of the named
vehicle. Give all other vehicles an extreme
vector, maximum at all earlier jobs and zero
at the last. Test with reserves one above
each earlier score and exactly the last score.
A cross with the same name accepts if the new
earlier values are all weakly smaller and the
new last value is weakly larger. Both directions
force equality. With a different name the
queried vector is the extreme one. It can only
pass the test for itself. Retain that one
vector under a single name. Hence

    leaves ≥ n·(2^(ms)−1)+1.

At n = 2^a, s,m positive, this forces depth
**a+ms** in a serial conversation. A [matching
protocol](../../Pinwheel/Collective/DispatchQuestion.lean)
sends the name first and the m scores back.
The dispatcher calculates the bit using the
reserves it already knows. For example with
256 vehicles and four 32-bit scores, a fixed
message needs 32,768 bits. A conversation
with joint preprocessing needs **136**. The
adaptive two-side OR bound is 3^d ≥ 2^136−255.
These numbers measure abstract observations.
The Pinwheel implementation has several more
costs including clocked idle time.

Separating the owners of the rows preserves
the lower bounds. All their local sends in
an interactive OR can be ORed first within
the score side. In a serial protocol, the
joint side can simulate whoever is speaking
for it given the public history. The serial
upper bound can also use a public name and
let the named owner reply. This argument
requires no extra signal on timing, speaker
identity or silence.

Local builds `dispatch-proof-03..05`. The
three direct checks on `feedback`, `solves`
and `optimum` report only propext,
Classical.choice and Quot.sound.

### Use almost every subset

Improve the invitation term in the vacancy
construction. Use *every* invited set S
of size at least m. Choose any m distinct
members as the named vehicles. A vehicle
excluded from S still has zero score on
earlier jobs and maximum on the last. Thus
on a cross between different sets, whoever
has been newly invited cannot be used up
early. One crossed schedule staffs the
last position regardless of how the m
members were chosen. Try to prove the
stronger factor

    number of accepted invitation sets · (2^s−1)^m

whenever all those sets have size at least
m. A convenient explicit family partitions
the fleet into m groups and requires each
group to invite someone. Its size for equal
groups of b vehicles is (2^b−1)^m. For s
and b both at least log₂(4m), check for
a serial lower bound n+ms and an upper
bound within two bits. Also test a
two-group selection with little room to
spare. Use the same proof and host limits.

## Interactive communication with many invitees

On the score side put an exclusive bidder
with a positive score at each earlier job.
They all have the highest score at the last
job. Each *other* invited bidder falls short
of the last reserve by one. Give outsiders
zero at all earlier jobs and the highest
score at the last. Use reserves between 1 and
2^s−1 inclusive. A vacancy means the early
reserves were low enough to remove every
exclusive bidder and the last was high enough
to keep everyone else out. Testing in both
directions orders the earlier prices one way
and the last price the other. They must agree
everywhere. Between distinct sets an outsider
wearing the other invitation guarantees
employment.

[Dispatch.overlap](../../Pinwheel/Collective/DispatchRoster.lean)
proves this even with arbitrary ID tie breaking
by the stated maximum rule.
[Dispatch.volume](../../Pinwheel/Collective/DispatchSets.lean)
gives both the serial and the adaptive OR
bounds for every family of K distinct
invitations of size at least m.

    2^serial ≥ K · (2^s−1)^m
    3^polls  ≥ K · (2^s−1)^m

Split n = mb vehicles into m groups. Take all
nonempty subsets per group. Their union can be
invited, giving [K = (2^b−1)^m](../../Pinwheel/Collective/DispatchGroups.lean).
When 4m ≤ min(2^b,2^s) both factors retain
at least 3/4 of the full powers. Since 9/16
exceeds half, a [serial
protocol](../../Pinwheel/Collective/DispatchMargin.lean)
for arbitrary invitations needs **n+ms** bits
or more. At n = 256, m = 4, s = 32, that
makes at least 384, compared with exactly
136 for a singleton.

[An explicit conversation](../../Pinwheel/Collective/DispatchQuote.lean)
works within **two bits** of this bound.
Transmit the n invitation bits. Pack the m
prices in radix 2^s+1, including the two
endpoints. One extra bit for all prices
suffices when 2m ≤ 2^s+1. Reply with one bit.
This upper bound needs a joint processor on
the score side. Reusing the serial bound for
all invitations on a protocol limited to
singleton or rectangular invitations would
be invalid.

Builds `dispatch-proof-06..11`. Direct checks of
`volume_or`, `interactive`, `quotes` and
`quotes_depth` all report at most the three
foundation axioms. These are communication
bounds. They omit local computation and do
not assert a corresponding clock cost.

### A one-leaf test

Beyond the group bound, try counting all
admissible subsets by splitting on the first
vehicle. At n = 6, m = s = 2 this predicts
(64−7)·9 = **513** leaves, one past the
binary limit for nine bits and 72 above
the product of two groups. Test the exact
decision depth obstruction and whether a
new upper bound is possible there under
the same proof limits.

### Price two jobs differently

If two people or more are available, at least
one survives the first job. A last reserve of
zero therefore forces yes. The upper endpoint
forces no. Only (2^s+1)(2^s−1) = 2^(2s)−1
price pairs need the score side. Try a
2s-bit request with a one-bit reply after
the invitation. For at most one invitee,
change direction after the invitation and
send the only two relevant scores. This could
improve the gap to one bit, including at the
one-leaf boundary. Count constant cases in
the worst-case depth. Use the same limits.

### Six vehicles, two jobs, two-bit scores

The branches excluding and including the
next vehicle require m and m−1 more names
respectively. This [recursive construction](../../Pinwheel/Collective/DispatchCensus.lean)
has 2^n choices at m = 0 and none at n = 0
with m positive. It attains the binomial tail
of subset sizes m through n. The proof uses
distinctness and membership, with no assumption
about the order of the chosen names.
`Dispatch.boundary` gives the predicted 513,
so at least ten bits.

[The exchange](../../Pinwheel/Collective/DispatchTwo.lean)
now needs at most eleven. For any n and s
its cost is at most n+2s+1. If the n-bit
invitation identifies just one vehicle, return
its scores. Otherwise [the endpoint test](../../Pinwheel/Collective/DispatchInterior.lean)
applies, even to an empty invitation by
checking locally if anyone was invited.
Transmit the compacted price pair or a dummy
word and receive a single bit. The dispatcher
handles both endpoints itself and uses the bit
in all other cases. No tag for the choice of
direction. Both sides know the invitation.
The difference between ten and eleven bits
in the six-vehicle example is open.

Builds `dispatch-proof-12..14`. Direct axiom
checks of `boundary`, `dual`, and `length_two`
report at most propext, Classical.choice and
Quot.sound. The two reasons to compare these
counts with the contact schedule are to avoid
mistaking an interactive gain for a property
of a chip and to measure the price of keeping
all scores at their owners.

## Put the answer at the end of the comparison

The initial score, flag and ID layout spends one
position on a carry in the score. Try packing
the whole ordering together instead. Set Q = 2^s.
Give vehicle i at score x the value i+n·x.
Insert reservations exactly in the gaps.

    bid                2·(i+n·x) + 1
    reserve r          2·n·r
    outside booking    2·n·Q + 1

Thus the **last** comparison is the staffing
bit, with no negation. It can go directly to
the meter. If n < 2^a and s ≥ 1 try s+a+1
comparisons. The all-ones word must remain
unused. Try to show this width is optimal for
the layout problem, allowing any fixed single
bit to signal staffing and any code preserving
the full order of bid types. Price a shorter
code for jobs on which that bit is unnecessary.
Order preservation is a restriction to be
examined. Codes that only ever compare
different vehicles might have more room.

Prove a queue compiler from arbitrary scores,
invitation checks, reserves and bookings to
opportunity rounds. Connect both the public
sample and a vehicle's own dates to that same
queue. Test one position and a count over
many positions. Then look for a demonstration
with an input edit affecting the whole queue.
Keep the same limits and separate costs for
the order comparison, the meter and the
hardware.

## The exact price of exposing a staffing bit

Let n and s be positive. Require a single
binary maximum contest with fixed labels
for each bid type and each fallback. A
tie retires every maximizer. Keep one zero
per word. Then the minimum comparison
widths, before retirement, are

| What the contest must do | Comparisons |
| --- | ---: |
| Award correctly | s + ⌊log₂(n+1)⌋ + 1 |
| Also expose occupancy at one fixed comparison | s + ⌊log₂(n)⌋ + 2 |

The public bit is **free** at n = 2^a−1.
It costs one more comparison for every
other fleet size. For example 255 vehicles
and 32-bit scores take 41 comparisons either
way. At 256 the prices are 41 and 42.

[The two encoders](../../Pinwheel/Collective/DispatchCodes.lean)
use the marked construction above and
a denser unmarked code respectively. In
the dense code bid x(n+1)+i+1. Reserve r
uses r(n+1). A prebooking can use the
same code as the highest reserve when
the flag is unnecessary. The local fallback
knows which case it supplied. The marked
code uses the odd/even flag on the least
significant bit. Both preserve full score
order with larger ID breaking ties.

[The lower bound](../../Pinwheel/Collective/DispatchDistinct.lean)
needs less. Opposite sides of any price
must compare strictly to the fallback, since
ties would finish the wrong ports. Even two
scores held by the *same* vehicle must be
different words. Use the higher score as a
reserve to separate them. Different vehicles
must have different words because they can
compete alone at reserve zero. Different
reserves are separated by a bid. Thus all
nQ bids, Q+1 reserves and the forbidden
word take distinct positions.

For a [fixed public bit](../../Pinwheel/Collective/DispatchFlag.lean),
all bids have to share the same bit value
because each could be a winner. Delete that
position. One remaining string must still be
spare. With high meaning occupied, add the
all-ones word to the bids before projecting.
With low meaning occupied, add the all-zero
word. No real offer can be this small since
even reserve zero must rank below it. Thus
nQ < 2^(width−1). No assumption about which
vehicle should beat which other vehicle was
needed for either lower bound. Both proofs
allow optional bookings, and neither one
depends on using them.

Builds `dispatch-proof-15..17`. The four
checks of `packed`, `compact`, `optimal` and
`dense_optimal` report only the three
foundation axioms. This is optimality for
a single ordered contest with these local
codes. It does not cover other ways to
compute occupancy across several contacts
or several rounds.

## What each site can read

[Dispatch.hire](../../Pinwheel/Collective/DispatchHire.lean)
identifies the highest local word with the
unique appointment, or the reserve or booking
if there is none. Give each job its own desk
playing the fallback. Job j can refer only to
its own fallback. It can lose temporarily to
a bidder. It then waits through every later
job. With the next job comes a fresh desk.

[Dispatch.issued](../../Pinwheel/Collective/DispatchReceipts.lean)
proves four readings from the same tape,
for any valid choice of format per job.
Assume an earlier prefix of t rounds has
made exactly the right vehicles eligible.
Number the m jobs from zero.

* The vehicle was eligible for the queue
  exactly if its receipt exceeds t.
* It got job j exactly at t+j+1.
* It finishes looking for work exactly at
  t+m+1.
* Desk j gets t+m+1 if a vehicle was hired
  and t+j+1 otherwise. It can distinguish a
  booking from an unfilled job using just
  its own program.

Thus even unmarked jobs have a **local**
answer. No global reader is required at
each site. Builds `dispatch-proof-18..23`,
including the import cleanup in 21.
`issued` has only the three foundation
axioms.

[The meter](../../Pinwheel/Collective/DispatchCount.lean)
tests B only at the last comparison of each
selected job. Give all other slots the empty
mask. Select only jobs with a flagged format.
Let C be the number of selected jobs, S the
number of those staffed including bookings,
N the total active slot count including
load. Then the sampled address is

    N − C + S.

`one_job` specializes the count to exactly
the desired occupancy bit. `all_jobs` counts
all the work. Supply a policy on that shifted
range. Builds `dispatch-proof-24..25`. Next
check the bridge through the guarded clock
and RX, qualify the initial fleet and prove
that the instructions at any one port can
be computed **without** the other inputs.
Compare that local program to the executable
compiler under the same search limits.

## One theorem through the clock

A [gate](../../Pinwheel/Collective/DispatchInvite.lean)
consists of one publisher's bit string and
one optional mask of the same length per
vehicle. Append a zero to the published word
for the final check. [A chain of these
gates](../../Pinwheel/Collective/DispatchAdmission.lean)
intersects all the permissions, ignoring a
gate where a vehicle waits. No list of
approved bidders is passed to a controller.

[Dispatch.Session.physical](../../Pinwheel/Collective/DispatchSession.lean)
now proves the complete transcript, a
clocked RX sample of the specified policy on
the selected occupancy count, the queue rules
for every receipt and both completion dates
that give each receipt, all on the same run.
The score matrix, reserves, bookings,
requirements, publications and enabled set
are inputs. Jobs can mix formats. With g
qualification rows and m jobs the cost is

    ports = n + g + m + 1
    N = 1 + ∑(publication width+2) + ∑(comparison width+1).

A disabled vehicle gets zero. At the first
failed gate it gets that gate's one-based
index. At later gates and jobs it has no
further effect. See `Session.declined` and
`Session.disabled`. A single requested job
specializes by `Session.read_job`. Where
there are no gates or no jobs the same
statements apply.

Builds `dispatch-proof-26..28`. Direct checks
of `physical`, `declined`, `disabled`,
`read_job` and `size` report at most propext,
Classical.choice and Quot.sound. As for the
[round theorem](#program-composition), the
premises include installation and the exact
contact, clock, drain and policy conditions.
No gate-level or electrical result follows
from naming this theorem physical.

## Whose input goes where?

[Opportunity.independent](../../Pinwheel/Collective/OpportunitySite.lean)
projects the whole action list down to the
give, drop and keep settings at one port.
Its executable compiler needs the initial
enable and a list of just three kinds of
jobs. Supply a bit string to compete, a mask
to require, or a width to wait. An idle
cover uses the same wait code. This includes
the comparison after the last test and
every retirement.

[Dispatch.Session.owner](../../Pinwheel/Collective/DispatchLocal.lean)
proves the projected program is obtained
by concatenating the owner's Gate and Job
choices. Supply public widths, clocks,
identities, row types and codebooks. A vehicle
uses its own enable, masks and scores. A
publisher uses its own word. A reserve
desk uses its own option and price.
`Session.controller` needs gate widths,
formats and selections for the controls
and table shift. In particular the apparent
use of all prices in the semantic score
matrix does not leak into a vehicle's TX.
The public results can reveal private
inputs. There is no secrecy claim.
Builds `opportunity-proof-03` and
`dispatch-proof-29`. Direct checks of the
three projection theorems report at most the
three foundation axioms.

### Experimental decision

At `397d09ee`, after completing the proofs,
try these independent checks under the limits
above. Compare the Python compiler with the
Lean local programs and a reference dispatch
by enumerating live vehicles, scoring the
original values and explicitly removing winners.
Check charges from event positions, poll
positions and both dates. A malformed mask,
width or code must be rejected. Give a case
where just one local outcome changes while
the controller succeeds.

Search for a demonstration which can absorb
all of the following costs against the
one-message lower bound. Count **all three
shared nets** (bus and both strobes), once
per **fast** tick of the whole cold session.
Thus require

    nms > 6 · (28N + 1863).

The three nets have fixed identities. Ignore
no idle time. Account separately for private
links, RX, meter, host traffic, programs and
total chip edges. The policy and table lines
are within the controller. Require support
for every singleton using the same code and
wiring. Use non-overlapping digit groups or
an antichain as above, a last-job policy,
at least eight jobs with at most 16-bit
scores as the first target, and also check a
larger score size. Limit the initial parameter
search to 512 vehicles, 32 jobs and 64-bit
scores. Allow variants of that same family
selecting just one vehicle. Seek a pair of
fixed schedules with a one-bit private edit
causing every award to change. Include
scaled controls where either the public answer
or the receipts fail. Decide connected replay
budgets separately after the measurements.

### Try the 400-vehicle fleet

Use 400 of the 405 words having one wildcard
in five rows of three letters each. Reserve
one unused word as an alias for vehicle zero.
In the second run let that vehicle also accept
its alias in the first row, changing only one
local test. Use the same words in the other
four rows. Both variants should retain every
singleton invitation. Check them all and prove
the general condition.

Each of eight jobs uses a threshold of 32,768
with 16-bit scores. Job j prefers vehicle j.
The next vehicle is a qualifying substitute
except at the last job. Place all other scores
below threshold. Ask only about the last job.

[Automatic layout](../../Pinwheel/Collective/DispatchLayout.lean)
takes the minimum number of comparisons for
each job given these probes. `least` proves
the slot inequality across the queue. With
seven dense jobs and one marked job this gives
209 slots, plus 25 to invite and one to load.
`fleet_limit` gives a margin of at least
**542 bits** over the three-net budget *if*
the predicted timing holds. This part is a
numerical consequence of the earlier theorem.
It does not establish the clock count. Build
`dispatch-proof-30`. The two direct axiom
checks use only the three foundation axioms.

Expect 414 ports, 1,248 devices, 8,443 slow
clocks per cold run. Require identical
installation and packet times, with one
EXCHANGE64 data change at site 1 and one
received bit changed. The relative sample
should move by four slow clocks. Before
connected tests, replay the exact Lean
programs down to all local offer, drop and
keep fields and the controller schedule
and compare the executable compiler on
the same inputs.

## Tests before installation

Clean `8c2197cf`, [trial driver](../../scripts/collective/opportunity_trials.py)
under `build/collective/opportunity-MODE-01`.
The command for an individual mode is
`PYTHONPATH=scripts python3.12 -B -m collective.opportunity_trials MODE`.
The unit test command is
`python3.12 -B -m unittest test.test_collective_opportunities`.

| Mode | Observation |
|---|---|
| unit | Seven tests pass, including malformed offers |
| roles | 5,184 two-row programs, all 16 pairs of exits, 124,416 port steps |
| queues | 32,768 binary queues with all enabled sets, price pairs and probes, 2,359,296 port steps |
| isolation | All 400 singletons before and after the mask change, 1.6 million row tests budgeted |
| layers | 2,745 unordered width lists through 32 slots, both price rules match |
| search | 1,015,808 dimensions, 408,610 strictly clear the three-net price |
| pulses | Nine raw traces, 5,506,152 port ticks |
| faults | Three paired program errors, all detected as predicted |
| soundings | 195,449 local action fields and 568 contacts plus policies match Lean |

For **last job only**, minimizing chip edges
among positive margins at these dimensions
gives n = 348, m = 2, s = 53 and a six-bit
margin. With m ≥ 8 and s ≤ 16, the winner
is 396 vehicles, eight jobs and 16 bits.
Its margin is 30. These optimize the specific
[search](../../scripts/collective/summons.py)
using a shortest invitation with ties as
implemented. Keep the 400-vehicle demonstration,
including all clocks. A compulsory test on
every row takes at least 26 slots in the finite
search against 25 with optional checks.
See the [invitation theorem](collective-invitations.md).
The extra row saves one slot at the expense of
three more devices and ports for their hosts.

In the raw pair, a one-bit edit at (1,15)
moves the answer from zero at 3775 to one at
3779. The scores, prices and all time positions
for inputs are unchanged. Jobs first use
vehicles 1 through 7 with no last award, then
vehicles 0 through 7. **301** pairs of dates
change. Only **nine** decoded exits change,
those of the eight vehicles and the final
reserve. Losing a contest earlier or later
affects both dates without changing the
eventual assignment.

A missing silence changes only port 1's dates
with RX one at 163. A late entrant changes
two ports' dates, the public word and RX.
Selecting the wrong contact changes RX
without changing the public word or any
port dates. In all three cases compare with
a correct partner.

### Connected source decision

Use the existing joined driver and
[replay limits](collective-arbitration.md#replay-decision)
for two fresh source pilots. First allow
1.5 million chip edges for `opportunity_small`
and `opportunity_controls`, 14 sessions
including one inside the delay allowance.
Then allow 27.6 million total for the two
`opportunity_fleet` sessions, predicting
13,750,683 each. Use a single Lean thread
per source generation with the existing
900-second per-session timeout. One session
at a time. Check memory before the second
pilot. Require all contacts, counts, dates,
the one-bit edit, the sole change in response
data and a 542-bit margin. Keep the
301-versus-nine distinction visible. Stop on
disagreement or resource pressure. Decide
digital replay after these results.

## The receiver sets a floor

`opportunity-source-01` at clean `45ed8116`
passed 14 sessions and 1,094,526 edges.
On comparing all seven ordinary cases with
the raw pilot, an extra check on elapsed
clocks caught the case with **no gates or
jobs**. It takes 1,983 slow clocks, 92 more
than extrapolating from the long tape. Its
sample, receipts and releases are correct.

In the [joined schedule](../../scripts/collective/duplex_pins.py)
the receiver asks to start at clock 261.
The request finishes at 506. It cannot
collect until this happens and the release
deadline of 386+28N arrives. Collection,
acknowledgment and release take 248+248+245
more clocks. Include 736 for installation.
The resulting receiver cost is

    736 + max(506,386 + 28N) + 741
      = max(1983,1863 + 28N).

This matches the seven elapsed counts.
The price search requires at least two
jobs, so all those N are above the floor.
Use the reset and service times of the
actual schedule for other compositions.

## A 400-vehicle assignment through the connected source

`opportunity-source-02` at clean `45ed8116`
took 960.484 seconds including the two
sessions. Each reproduced 13,750,683 edges.
In both, all 414 date pairs, public votes,
winner strings, assignments, bills, count
and full raw bus identity agree. The first
packet change is the only change, bit 48 at
port 1. RX returns zero at slow position
4,125 then one at 4,129 with respect to the
installed schedule, before adding the 736
installation clocks. Of the 301 changed
pairs, the nine changes in decoded exits
are at ports 1 through 8 and 413.

| Per cold run | Price |
|---|---:|
| Devices, each with its own host interface | 1,248 |
| Devices on the slower clock | 831 |
| Program words | 2,496 |
| Private site nets plus two local to the controller | 416 |
| Shared nets | 3 |
| Total requests including installation | 18,742 |
| Sum of transaction lengths in local port clocks | 4,629,296 |
| TX payload bits including control streams | 788,663 |
| Answer bits via RX | 1 |
| Wall clocks, slow | 8,443 |
| Wall clocks, fast | 16,886 |

**50,658 < 51,200**, even charging all three
shared wires at every fast tick including
installation. The right hand side is the
necessary score message for a dispatcher who
could ask about any single vehicle or any
reserve vector. It is a worst-case statement
about a fixed message for a family of queries.
The two examples are checks of the controller,
not a claim that describing their difference
needs 51,200 bits. The physical computation
pays for 788,663 TX bits locally and concurrent
service. A dispatcher allowed to send its
query first can change this comparison
substantially.

### Replay decision

[Runner](../../scripts/collective/opportunity_pins.py)
suites `opportunity_small opportunity_controls
opportunity_fleet` in order, clean checkout.
Allow 28.7 million edges *per digital model*
and for each source regeneration. Use the
[same limits](collective-arbitration.md#replay-decision)
as before including one source interpreter
at a time. At most four simulator processes.
Check both pilots field by field except
the source flag and simulator partitioning.
Expect 16 sessions, 28,595,892 edges and trace
`c120dd92019f13900629313f814dfc165d396a86619a1285cd51c602593748cc`.
Neither digital cut models physical loading,
absolute cycle time or clock recovery.

## Fleet replay on both digital models

`opportunity-01` from clean `5fdaf01e` completed
in 10,064.813 seconds. The three registered suites
above passed on unchanged RTL and zero-delay guard-03
gates. Each model matched the regenerated connected
source on 28,595,892 chip edges over 16 sessions,
with the predicted trace digest. The two result sets
were byte-identical and both had digest
`35491215a62d9b6bb3e3e88b4a1112e00c3e4ada6496a57bc10c160b723bf7f4`.
Comparison with all 16 earlier source-only pilot
records found no difference except for source-only
status and partitioning.

This closes the digital comparison, including the
one-bit change, eight assignments, nine exit changes,
301 changed pairs and the deliberate failures in the
small cases. The same fixed schedule can be emitted
by the [shared program](collective-language.md#which-callers-use-it).
The 1,248 concurrent interfaces, shared-line
assumptions and timing model remain essential.
The test does not measure loaded-wire delay or the
achievable clock of that installation.

Keep `build/collective/opportunity-01` and both pilot
directories locally, including the per-chip logs,
source inputs, digests and full failure controls.
The replay uses local dependencies as described in
[the main study](collective-protocols.md#simultaneous-pin-experiments).
No separate archive or independent recovery test.
