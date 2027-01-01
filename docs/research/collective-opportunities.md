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
