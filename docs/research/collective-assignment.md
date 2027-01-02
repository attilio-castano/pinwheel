# Can two finish times solve a private assignment problem?

The [ranking experiment](collective-standings.md)
allows a selective silence until a member loses.
What if a listener could **lose repeatedly but
never retire**? Let it carry a private list of
service requirements, one per round. Try to
obtain the exact minimum total shortage and
minimum total absolute mismatch over *all*
assignments of offers to requirements, from
its two dates. No listener following the
successive winning words. No per-offer messages
addressed to that listener. Independent plans
run simultaneously. Compare with one central
machine following the wire and with sending
the same plan to that machine.

The reduction of a one-dimensional assignment
to sorting is standard. See
[Cuturi, Teboul and Vert](https://proceedings.neurips.cc/paper_files/paper/2019/file/d8c24ca8f23c562a5600876ca2a550ce-Paper.pdf#page=2).
The experiment concerns the realization and
observable costs. Use an independent proof for
integer levels and an independent assignment
solver on small cases.

## The proposed interaction

Continue with [the same duplex guard images](collective-reciprocity.md).
Select k distinct descending offers in d-bit keys
by running k rounds. Give duplicate providers
different low bits if each should count.
Identical keys still denote a *single* supply
unit. Reserve key 0 for missing supply.
One leading one gives the best level 1.
A zero followed by one gives level 2.
In general use one plus the number of leading
zeros, including level d+1 for an empty round.
This is ordinal coding. Consecutive integers
need not differ in level.

Give each listener one ordinary pair of guards
and one private TX.

1. Offer A in the load. Never drop there.
2. During a comparison always lose on B, like
   a port whose key is all zero. The listener
   can offer A or choose silence for each bit.
   Include one permanent A cover at comparisons,
   so these choices cannot affect either sample.
3. At retirement stay silent, with **both**
   drop masks clear. The listener will return
   from a late loss or stay live if no B arrived.
   Therefore it starts every round live. Real
   winners still retire. Keep their masks,
   priorities, marks and the policy meter.

Take a private plan p of k requested levels,
sorted best first, each from 1 through d.
In round j offer A only for the first p[j]
bits. Let s[j] be the actual winning level,
including d+1 for any missing unit. The local
state should allow entries through the first
winning one, inclusive, or the entire scan
if empty. Predict these results in clock units.
N = 1 + k(d+1). R is the number of relay hits,
D′ the unused detector credits computed from
the other clock.

    R − 1   = sum min(p[j], s[j])
    D′ − 1  = sum s[j]

The extra one in both equations comes from the
load. An empty round supplies the extra live
exit at retirement. This would make D′ − R
the best attainable total shortfall,
sum(p) − (R−1) the minimum excess and their
sum the minimum absolute mismatch. All three
objectives here use the first k units including
padding. For the shortage objective it should
also be optimal to choose the best k of any
larger supply. Absolute mismatch need not have
that property.

## What to try to disprove

* Monitor reports contaminate the sort, tag
  the common data pulses or leak during drain.
  Compare simultaneous observations and full
  shared-wire traces. Include a disabled port
  to keep the longest relevant drain unchanged.
* Empty rounds, duplicate keys, a false zero,
  an all-ones key, an unsorted demand plan,
  changed marker times and accidentally retiring
  the monitor should have distinguishable tests.
* A short elapsed run conceals a large upload.
  Measure cold edges, all host ports, commands,
  private bits, pin traffic, public traces and
  readout arithmetic.
* The comparison may be doing more than
  assignment. Try arbitrary binary masks on
  the listener and determine exactly what the
  one relay and its parity can implement.
  In particular try functions of counts above
  multiple thresholds.

## Limits

Start at `75d022cc` on the local investigation
branch. Keep one Lean thread during existing
replays. Use the same [local budget](collective-standings.md#limits-and-first-checks).
After the current runs, try exhaustive small
instances and a bounded set of larger cases,
up to two million live states in a partition.
Use `assignment-*` tags. Record the pin targets
before measuring. No change to the installed
instruction set, candidate, layout or external
services.

## The assignment result

[Assignment.assign](../../Pinwheel/Collective/AssignmentClock.lean)
derives all three answers from a single
sampled execution.

* Each provider gets its local rank in the
  first k, with a separate code for absence
  and one for still waiting.
* Public data gives the actual sorted prefix.
  The meter addresses a Boolean decision about
  its length.
* Each listener decodes its own optimal costs
  for its private plan from two local dates.
  No common record of the plans is an input to
  the proof. Listeners may disagree.

For example, suppose the winning levels are
1, 3 and 5 and a plan asks for 2, 2 and 4.
Then the delivered total is 9. The shared
amount is 1+2+4 = 7. The listener reports
shortage 2, excess 1 and mismatch 3. Changing
the plan to 1, 3 and 4 keeps the two totals
9 and 8. It changes the shared amount to 8,
shortage to 1, excess to 0 and mismatch to 1.
A change in the overlap says something about
the *shape* of the two lists that knowing both
totals alone cannot tell us.

### Why optimal?

At level j any request at j or better must
receive a unit at j or better or pay one unit
of shortfall for crossing that threshold. If
there are B such requests and A such units,
at least max(0, B−A) pairs must cross. Sorting
attains that number exactly. Each list has all
its qualifying entries first. Sum this equality
over thresholds. With the two lists exchanged
the same argument gives least excess. Adding
them gives least absolute distance for that
fixed supply, the unnormalized one-dimensional
earth mover's cost.

[The cut bound](../../Pinwheel/Collective/AssignmentCut.lean),
[simultaneous minimization](../../Pinwheel/Collective/AssignmentLayers.lean)
and [best subset for shortage](../../Pinwheel/Collective/AssignmentSelection.lean)
include arbitrary permutations and allow
repeated levels. If only one unit is needed at
level 2 from {1, 2}, the strongest has zero
shortage but one excess. The weaker has zero
of both. This is why only shortage has the
extra subset guarantee. For an empty pool the
chosen list is entirely level d+1. The missing
unit penalty is part of the model and may be
inappropriate if each failure has a fixed fee.

### How it gets there

1. [The ordinal code](../../Pinwheel/Collective/AssignmentTier.lean)
   makes the position of the first high bid
   the level. [Assignment.mirror](../../Pinwheel/Collective/AssignmentPreserve.lean)
   preserves both votes and every original
   port's charges with one A cover. This
   statement ends before the closing drain.
2. [A listener](../../Pinwheel/Collective/AssignmentListen.lean)
   can only move from live to late until the
   exit. [One scan](../../Pinwheel/Collective/AssignmentScan.lean)
   charges the relay on the intersection of
   the live prefix and the private mask. The
   detector leaves one credit per position
   reached and an extra one if B never came.
3. [Assignment.reader](../../Pinwheel/Collective/AssignmentRounds.lean)
   sums this for arbitrary binary masks.
   [The compiler](../../Pinwheel/Collective/AssignmentPlan.lean)
   chooses the first p positions. The resulting
   overlap is exactly min(s,p), even on a
   missing unit. [Assignment.solve](../../Pinwheel/Collective/AssignmentSolve.lean)
   then proves both decoders and the optimality
   claims. After a query the listener needs
   N, the two dates with their known origins
   and units, and its requested sum for excess.

Budget d+1 slots per round plus the load,
one clearing slot and the standard drain.
The same [clock assumptions](collective-standings.md#one-local-program-per-member)
apply. An extra listener needs its own TX,
two guards and a private Y net. It adds no
slot or public line to a covered sort. The
proof assumes sorted local demand plans and
counts distinct keys. The top tier has more
space for distinct low IDs than the lowest
tier. Reserve a suffix wide enough for the
largest required multiplicity. The formal
formula gives an actual zero the same level
as a missing unit. Exclude zero when using
that distinction for supply. Local Lean builds
`assignment-proof-01..12` include the
composition theorem. No digital pin result
is inferred from it.

## A larger question for the listener

One listener can choose every cell of a k by d
binary mask. Look at column l. Its live entries
should form a suffix of the k rows, since the
winning levels are nondecreasing. This suggests
a reusable primitive. Represent a question as a
sum of functions of counts beyond thresholds.
Try to characterize **all** functions obtainable
by one relay hit count, both as integers and
modulo two. Account for arbitrary binary masks,
the padded tail, boundaries and the limits of the
decoder. Try to find a small additional operation
if the algebra has a strict obstruction. Use the
existing proof budget and small-instance limits.

## Testing the compiler

Use [Contest](../../scripts/collective/standings.py)
and [Plan and Count](../../scripts/collective/assignment.py).
The compiler takes one key and one local question
per provider, two bit masks per row per listener,
and an optional count table. A comparison cover
costs one extra port group. Every question must
be compiled before hearing the data. The checking
code may sort the active roster. The TX words
must be computable without it.

Keep the comparison and resource limits above.
Use all subsets of eight named keys with at most
eight repetitions for rank, switching questions
at individual ports, and all assignments with
up to four units and five possible supply levels.
Try every pair of listener masks up to width four
on one row, and tuples of distinct listener types
on longer tapes. Include exhaustion. Check both
measured balances against a formula that reads
only the winning words, that port's program and
its fixed dimensions. For the raw checks allow
up to 50 million port-ticks in an attempt.
Use fresh `standing-*` tags after the pending
comparisons. Keep digital budgets separate.

## First measurements

At clean `6c51d11e`, `standing-plans-01`
checked 529,200 assignments of indexed units
in 4,410 instances against the ordered
calculation. This compares shortage with all
choices. For excess and absolute mismatch it
takes the best four units as given. The raw
experiment also exercised the ID suffix and
a disabled provider. [Listener masks](collective-listeners.md)
were tested separately.

In `standing-pulses-01`, make just the top
of 32 suppliers available again. The first
flat plan wants level one. Its shortage
drops from 122 to 112. Each of the eight
counters for correctly placed grades goes
from three to four. In total 32 ranks,
16 cost triples and eight counts change,
along with the RX bit. Test all 56 private
results at the pins. Hold all timings fixed.
There are 353 slots plus the clearing slot.
Use 177 devices, 11,747 elapsed guard clocks
including service, and at most 5.6 million
source chip edges across the pair. Require
bit 61 of the private input on port 31 as
the only change in request data. Use the
[standing order budget](collective-standings.md#first-pin-budget)
and separate replay decisions after the
pilots.

The [connected pilots](collective-standings.md#connected-pilots-and-replay-decision)
reproduce every predicted result. The
availability pair takes 3,571 commands,
882,953 local host service clocks, 169,148 TX bits
and 11,747 elapsed slow ticks each. RX is
zero at 6,009 then one at 6,013. All 56
private results change at once even though
the only different response data bit is RX.
The two private dates at each port are decoded
from **timing**. This pilot covers the joined
Lean pin model.

[Both digital replays](collective-standings.md#replay-at-both-digital-cuts)
at clean `8d02faf3` reproduced this pair,
including all 56 changes and the full
packet schedules.
