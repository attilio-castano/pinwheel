# One wire at two time scales

The [one-line histogram](collective-one-wire.md) raises
a question about the proposed skew control. Is a small
change to an offer time guaranteed to leave all logical
charges alone? If so, can the surviving uncertainty in
the exact time **do work**?

## Prediction before testing

A logical symbol lasts p ticks. If inactive, no tick
matches. If active, allow any support from a fixed family
of subsets of [0,p). A guard of stride pd tests this
predicate. Compare with a guard of stride d on the
logical symbols. Seek the following exact characterization.

* If all allowed active supports contain tick j, logical
  hit counts agree at every block boundary. If q is the
  number of logical symbols until the next eligible sample,
  the raw phase is pq+r with 0 ≤ r ≤ j. A skipped block
  keeps r. A quiet eligible block resets r to zero. An
  eligible active block sends r to the first member of
  its support ≥ r. Prove this for arbitrary streams and
  arbitrary d ≥ 1. Account for the final fractional phase.
* Conversely, if a common tick is absent and choices are
  independent, try forcing a miss in at most p consecutive
  active blocks at d=1. At larger d use padding between
  tests. If an earlier match would make a later one
  impossible there may be a stricter condition.
* On one four-clock TX, delay each transmitter by zero
  or one. The two pulse shapes share tick one. Hence
  expect no silent failure under this perturbation and
  correct results even when one or both falls move by
  a tick, by flooring both time differences. Allow
  asymmetric support changes at individual symbols.
  Keep the on-grid decoder as a control. Try an actual
  error one clock farther out.

The residue maps look like closure operators on a chain.
Composition can generate more than closure operators.
Compare with the [earlier programmable profiles](collective-catalan.md).
Try proving a compilation law including the logical
bill, residual program, valid input range and output
deadline. Find which products of closure operators
are actually useful on a shared predicate.

## Ordered bookings on the same wire

Take k tasks with dates strictly increasing in task order.
All participants must allow each selected pair. At each task j
number the possible dates j through j+F−1, using zero-based
indices. This exactly trims an unrestricted k by (F+k−1)
problem when asking if **all** k tasks fit. Ask two questions.

1. How far through the list of tasks can we get subject
   to the trimmed date windows? A prefix can leave room for
   later tasks even if no completion exists.
2. How many of the kF candidate pairs are vetoed?

A direct private ballot is a k by F rectangle. Transmit
it by diagonals of actual dates. At frame i list the
vetoes at (j,i+j), from j=0 to k−1, then one mandatory
sink. Each bit takes four clocks. Any veto makes the
wire low. The usual stride-four observer should count
all vetoed pairs plus F. Put a second observer on the
same net, with stride 4(k+1). Expect one match per
frame. If the previously reached phase was r, the next
phase should represent

    min({j ≥ r with (j,i+j) vetoed} ∪ {k}).

Prove that this is optimal, even when it advances many
tasks at once. A nondecreasing choice of frame indices
corresponds to strictly increasing dates. Try ending
the slower stream on the last such match. Read both
answers from two BUSY falls. Look for a pair of inputs
separated by one clocked symbol at the very end but by
many tasks in the result, with identical veto counts
and identical marginal opportunities. Keep one-tick
offer skew. Price the crest of the FIFO demand.

### Removing the mandatory hit

Try using **exactly kF bits**. Change the slow stride
to 4k, keeping the number of credits at F. A frame with
no eligible veto may report complete success by omission.
If no such frame occurs, predict a precise phase at
the last fall. If one does occur, expect at most F−1
data hits, hence a fall on or after the next period.
Charge the longer worst-case drain. Decide whether
this also works with distorted pulses. Investigate a
communication lower bound for fixed independent uploads,
and the costs of an adaptive or serial solution. In
particular adaptive queries can walk a boundary and
skip many entries. Compare the costs of the count and
the scheduling query separately. Include a comparison
with sending the inputs to a controller and returning
a decision. No claim about general sequence alignment.

### Scope

Keep [the local limits](collective-protocols.md#initial-allocation).
For this line allow up to 20 minutes of single-thread
search and 100 million raw guard ticks in the host
experiments. Enumerate small programs against independent
subsequence or scheduling oracles. Probe one large instance
using ordinary encodable strides up to 256 before
considering other rhythms. Allow 8 million chip edges
on the source engine after recording specific controls.
Record the outcome and budget before any RTL or gate
checks. Keep proofs, simulations and physical hypotheses
separate. No new clocks, ports or instructions on the chip.

## The exact test

The prediction holds, including the sharp length.
[First.pay](../../Pinwheel/Collective/BlocksFirst.lean)
gives the exit time for an arbitrary single block.
[Shape.single](../../Pinwheel/Collective/BlocksLift.lean)
works for **every** symbolic stride d ≥ 1.
A word is a list of logical bits. Substitute one raw
block for each bit, independently, all with the same
valid sampling tick j < p. Starting with phase pq+r
where 0 ≤ r ≤ j, we have

    raw hits at stride pd = logical hits at stride d
    raw exit phase = p × logical exit phase + final residue.

Thus the same predicate can be shared by several
observers, even with different strides. Only one
sample is needed somewhere in each true block at a
known tick. Additional matching samples need not be
contiguous or even predictable. A false block must
be dark. The induction keeps the carry, so the
interface includes the timing state for further work.

[Packed.lift and Correct.stack](../../Pinwheel/Collective/BlocksCompose.lean)
give two different ways to build a larger program.
Serial concatenation passes logical phase and residue
to the next piece. Refining the clock again multiplies
the length and stride and leaves the bill unchanged.
For widths k then p, an input phase p(kq+r)+s exits at

    p(k q′ + F(q,r)) + G(kq+r,s),

where q′ is the logical result. The premises check
the two digit ranges separately. A bound on the total
phase alone would admit forbidden low digits.

Conversely, fix any family of possible true blocks
of width p and any d ≥ 1. [exactTest](../../Pinwheel/Collective/BlocksConverse.lean)
only has to examine the hits with one independently
chosen true block per stride, followed by d−1 dark blocks.
If the common tick is absent, exclude the present
eligible tick on every successive choice. Either a
match is lost or the residue grows strictly. At most
p choices are needed. This gives a finite test length,
even though the positive result holds on unbounded traces.

[exactLength](../../Pinwheel/Collective/BlocksSharp.lean)
proves optimality. Take all shapes without two consecutive
holes, including each shape with one hole. There is no
common tick. Each test moves the residue by at most
one until the last position, so all shorter series pass.
The converse assumes independent choices of shapes.
When choices are constrained by history this criterion
can be conservative.

## The observer returns both states

For any guard of representable stride pd with LOW 1
and a halt, take N credits, one more **or greater**
than the number H of hits during the input word.
Assume accepted START, no matches from first eligibility
until data, the block conditions above, and a sustained
match by j ticks after the nominal end T. Write Q
for the final logical phase. [Start.reported](../../Pinwheel/Collective/MeterReport.lean)
proves the BUSY fall has date

    T + p × (d × (N−H) + Q) + δ,    0 ≤ δ ≤ j.

**One timestamp gives both H and Q**. Discard the
remainder modulo p after subtracting T. The quotient
modulo d is Q. The remaining quotient is N−H. The proof
allows any behavior in the transition into the drain
and bounds the date before T+pd(N+1).
The residual δ can also be useful, but only with a
separate argument about exactly how it was produced.

[Ballot.read](../../Pinwheel/Collective/SampleLineBank.lean)
specializes this to one ordinary TX bank with any
number of senders. Time the first data bit at t or
t+1, independently per sender. Then transmit each
subsequent bit after four clocks. Every active symbol
is low at offset one, regardless of the number of
participants and who is late. After the last boundary
all transmitters go idle low within one tick. The
theorem derives the report for each observer
independently from the same ballot.

### Removing the reserve

If the input has at most dN logical symbols and N > 0,
the same date formula holds **including** H=N.
[When the last hit spends the last credit](../../Pinwheel/Collective/MeterSaturate.lean),
its wake date is the end of input plus the entire
outgoing phase. The length premise matters. Extra
blanks could otherwise continue after the last fall.
[Ballot.complete](../../Pinwheel/Collective/SampleLineComplete.lean)
covers all data streams within that length and includes
the zero- or one-clock launch skew. The theorem sizes
N before seeing any vote.

For the ordered booking comparison this suggests a
particularly simple decoder. Give the fast and slow
guards one credit per stride in the data, exactly.
Subtract the same nominal end from each fall and
divide by four, flooring. The first should report
the number of **available** task-date pairs directly
since mandatory vetoes cancel their own credits.
Cap the second at k to get the longest feasible prefix.

## What the phase optimizes

[Uniform.optimal](../../Pinwheel/Collective/StagesBooking.lean)
characterizes every feasible prefix, including with
an initial phase q. Here q means that the tasks
numbered below q have already been booked. A frame
books the entire open run starting at q. The resulting
first unbooked task r vetoes this frame, unless r=k.
For any solution going further, task r must therefore
use a later frame, and so must every successor. Drop
the first frame and proceed by induction. Conversely
the greedy choices give a witness.

[Uniform.all](../../Pinwheel/Collective/StagesDates.lean)
starts from an arbitrary availability predicate on
the full rectangular calendar. Every strictly increasing
assignment of **all** k tasks to dates in [0,F+k−1)
satisfies i ≤ date(i) < i+F. Subtract i to obtain a
nondecreasing sequence in [0,F). The inverse adds i
back. Thus the triangular corners removed from the
calendar never affect full success. The prefix score
and available count only concern the retained band.
Recovering a **witness** on a device is a separate
task from hearing the score.

## A possible stronger interpretation

The [receipt lemma](../../Pinwheel/Collective/StagesScore.lean)
shows the score is exact for both formats, with
or without a mandatory match. With padding, every
frame matches once. Without it, a miss guarantees
a score of k after capping. But what exactly have
we thrown away with the cap?

Consider a repeating job with k steps, served in
order by slots numbered 0,…,k−1 in each frame. Slots
are either open or vetoed, never consumed twice.
Only the slot's step may use it. A new job after
step k−1 starts at step 0 in a later frame. Predict
that the **uncapped** number M from the slow fall
is the longest prefix of 0,1,…,k−1,0,1,… that can
be served by *any* increasing subsequence of the
open slots. Thus M/k is completed jobs and M mod k
is progress on the next job. The fast observer counts
capacity C, so C−M would measure exactly how much
capacity this ordering constraint costs.

Try arbitrary lengths, starting phases and strides.
Test against a separate dynamic program allowing
voluntary skips at every open slot. Seek a family
where C stays fixed and M varies across many jobs,
and a characterization of when two strides give
ordered answers on every input. Check possible
composition or compression. Use the same host budget
above. No extra engine or gate runs implied.

## What the second fall really measures

[Serving](../../Pinwheel/Collective/StagesServing.lean)
allows **any** strictly increasing choice of open slots.
Slot t may serve step i only if t mod k = (q+i) mod k.
This includes voluntary skips, even when the present
slot is usable. Let M be the greatest number served.

[capacity](../../Pinwheel/Collective/StagesCapacity.lean)
proves an exact version of the guard accounting bound

    q + kH + M = W + Q

where W is the number of slots, H the number of
guard hits and Q the outgoing phase. This holds even
off a frame boundary. When a slot is unusable the
subsequence must skip it. On an open eligible slot
we can bring the first choice forward to that slot
and keep every later choice. The recurrence exactly
matches the guard's consumption of time. The theorem
`split` adds the optimum on the first word to that on
the second starting at Q. The only state needed across
a cut is **the actual guard phase**.

With q=0 the slow fall therefore gives kN−W+M steps.
A frame-aligned ballot with N=W/k gives M directly.
For stride one M is the number C of open slots, so
the fast observer is simply the first member of the
same family. This differs from [the interval scheduler](collective-booking.md)
with automatic advances on alternate stages. Here all
stages use the same resolved wire in a rotating order.

### Which observers always agree on a bound?

[divisors](../../Pinwheel/Collective/StagesDivisors.lean)
shows that stride d scores at least as high as stride k
on **every word** exactly when d divides k. Reduce
the label equations modulo d to prove one direction.
For the other, close k slots then open just one.
Stride k can take it. Stride d can do so only if d
divides k. Trailing vetoes can align any desired
observer lengths without changing either optimum.

### Further prediction

Equality with the fast observer is interesting. To
take every open slot, the number of vetoes strictly
before **each** open slot must be divisible by k.
Equivalently every run of vetoes preceding an open
slot has length divisible by k. Seek a proof that the
lossless strides are the divisors of a single GCD.
With one open separator per group, feeding private
prefixes of vetoes should yield a GCD of collective
maxima, together with their sum. The loss C−M would
be the minimum number of **additional** vetoes needed
to restore alignment, with arbitrary final padding.
Ask about the joint costs for several strides, the
difference between independent and simultaneous repair
and how many such observers suffice. Charge deterministic
end corrections, the drain and all observers. Same
host limits. No new circuit proposed.

## From votes to a time

[The pooling rule](../../Pinwheel/Collective/StagesJoint.lean)
resolves each voted position and any mandatory hit.
A task-date pair remains available exactly if every
sender allows that pair. [scheduling](../../Pinwheel/Collective/StagesClock.lean)
takes an ordinary TX ballot, the usual drive, launch
and idle assumptions, exact taps and two guard
executions. It proves the two falls and the score
equations above for either padding policy. Each
sender can independently start at t or t+1.

In fact [observe](../../Pinwheel/Collective/StagesClock.lean)
gives one formula for **any** such observer. Give it
N positive credits, a four-clock base and stride 4k
with LOW 1, such that kN ≥ W. For any word of length
W, even one ending in a partial frame,

    BUSY falls at t + 4kN + 4M + δ,    δ ∈ {0,1}.

The origin **need only know the program**. The input
can even be shorter than the budget. Subtract t+4kN
then divide by four to hear the largest possible
ordered service M. The latest possible fall is the
same expression with C for M and one for δ. This
does not prove a particular sender can refill fast
enough. See the wire experiments for service.

The [cadence detector](collective-cadence.md)
will try to use this timing internally.

## Host and pin comparison

Keep W ≤ 65,535 and 4k ≤ 256. On the host compare
all small calendars with arbitrary ordered subsequences
using an independent reachable-prefix recurrence.
Check every partner for the very small simultaneous-message
comparison below. Exercise all single-party words through
length 12 with both marker policies on small rectangles,
plus short pairs with all sender delays, individual
boundaries and the programs below. Keep the total below
100 million raw ticks across attempts.

Try these families from reset on the Lean network engine
within the eight million chip edges above. Compare with
[the independent calendar model](../../scripts/collective/stages.py)
and every enable wave and packet. No host events use
the inputs except TX contents. Include steady all-veto,
all-permit, multiple restarts, a terminal partial prefix
and failure on a control beyond one tick of skew.

* At k=16, F=64 change only the last two frames.
  Task 0 and task 1 each have one chance. Interchanging
  these chances should switch the maximum prefix
  between 16 and 1. The other fourteen tasks have
  only the last frame. Keep every frame and task total
  fixed. Use 16 participants and both formats.
* At k=64, F=1023, alternate frames granting the
  first 32 tasks with frames granting the last 32.
  Compare with all first halves followed by all last
  halves. In both cases finish with one closed frame.
  Predict C=32,704 in both and M=32,704 versus 64.
  Both sender words have 65,472 bits. Test sustained
  64-bit refills every 256 clocks with one sender
  delayed by a tick. Compare both runs on a fixed
  drain allowing even an all-open word. Use one
  small analogue with both senders late.

Separate the cold program load, runtime request count,
actual falls, service schedule and fixed release. Revisit
the replay budget after these checks.

### Fixed messages and a serial alternative

At least two senders, one private message each and
an external reader. No knowledge of the others' choices
is available when encoding. For **either** count C or
the combined answer, every calendar requires a distinct
message from each participant. To distinguish two inputs
let another sender allow only a position on which they
differ. Others allow everything. The count differs.
Thus W=kF bits each are necessary for fixed-size binary
messages here. One unmarked ballot meets the bound
and overlaps all participants in W wire positions.
That is PW bits supplied by hosts with P participants,
plus control. A serial upload into a controller uses
PW data bits and requires computing the same function
and returning the decision. A controller attached to
the same resolved wire could also run a linear scan.

Even permitting interaction on a deterministic public
blackboard, with a named binary speaker determined
by the transcript and the result public at a leaf,
computing C needs at least ceil(W log₂ P) bits in
the worst case. Consider the P^W inputs assigning
exactly one veto per position. All have C=0. Equal
transcripts permit any mix by participant, by induction
on the sent bits. For different assignments mix at
a disagreement so neither vetoing sender contributes
a veto there. This gives C≥1 at that same leaf,
a contradiction. The bound counts serial binary
answers. It does not apply to simultaneous electrical
resolution or to protocols that can signal by silence
without charge.

For the **prefix alone**, erase all permissions that
occur on no private prefix reaching that task.
These deletions are harmless even after intersection
with any other calendar. Conversely, if the remaining
supports differ, use a private path reaching the
disagreement and allow only that path on the other
input. The two prefix lengths differ. This classifies
the possible messages exactly.

Let U(k,F) count the classes, with U(0,F)=U(k,0)=1.
There is one blocked first task. If its earliest
grant leaves i frames including that one, its i−1
remaining bits are arbitrary and the suffix has i
frames. Hence

    U(k,F) = 1 + Σ(i=1…F) 2^(i−1) U(k−1,i).

Thus ceil(log₂ U) bits per sender suffice by numbering
the classes and are necessary. This counts the minimum
binary message, without an efficient decoder claim.
With feedback one can instead ask for the current
task at the current frame. Success increments the
task, a veto increments the frame. At most k+F−1
predicate queries suffice for the trimmed prefix,
with up to P replies each in a serial version.
This much faster method omits C and repeated service.
The prices have different objectives.

For the skew control use two identical words 10.
Their first positions overlap. Delaying just one by
two clocks should extend that single veto into the
next symbol, changing C from one to zero with all
time differences still on the grid.

## First results

`stages-test-01` passed all six host groups. These
include all 35,978 single words with their chosen
task and frame dimensions through twelve positions,
in both formats. A second dynamic program keeps
**every** reachable prefix length at every open
slot. A third oracle enumerates all strict date
assignments through nine positions. Also tested
8,448 small ordered ballot pairs under both formats
and all four skews, support classes against every
partner on five small rectangles, and unaligned
visits from every phase through stride eight.

The [network checker](../../scripts/collective/stages_pins.py)
requires the same private and collective row and
column totals on all matched pairs. In the 16-task
test a single EXCHANGE64 from sender zero changes
four payload bits. The fast report stays at 16,
the slow report changes from 16 to 1. Without a
marker the request starts at 4,081, the falls at
(4,498,4,498) become (4,498,4,438), and all 292
runtime replies agree. With markers, at 4,337,
the falls at (4,754,4,754) become (4,754,4,694)
and all 308 runtime replies agree. Wall totals
including independent upload and the deliberately
conservative release are 9,515 and 10,027 clocks.
The slow observer alone has a shorter possible
deadline in the second design. The fast one limits
the joint worst case.

### Same available time, 511 times the service

For 1,023 frames of 64 tasks the predicted change
from 32,704 useful steps to 64 occurred exactly.
That is 511 complete jobs versus one. Both have
32,704 open positions. Both fast guards see 32,768
vetoes. The slow one sees 512 versus 1,022.

| After the independent installations | Alternating | Grouped |
| --- | ---: | ---: |
| Nominal data end | 262,226 | 262,226 |
| Fast BUSY fall | 393,043 | 393,043 |
| Slow BUSY fall | 393,042 | 262,482 |
| Capacity left unused | 0 | 32,640 |

One data line, four chips, two instructions each,
one quad host per chip and external sensing of BUSY.
The senders each upload 65,472 bits, exactly 1,023
full EXCHANGE64 packets. The first has a delay
of zero on sender zero and one on sender one.
Subsequent refills start four clocks ahead of the
next 64 symbols at 256-clock intervals. A transaction
takes 248 clocks. Only 1,020 requests have different
operands, with 32 changed payload bits each. All
2,054 runtime replies agree including checksums.
2,066 commands through release at 524,118.
Including uploads and final replies both cases
take 525,099 wall ticks. This is a test of sustained
service, with no claim that a particular host would
supply these parallel deadlines.

The 10 / 10 timing control gave C=1 with one tick
of skew. At two ticks the fast observer reports 0.
All three runs give M=0. The host replies agree.
The later sender's transaction and its end shift
with its assigned delay.

### Replay decision

Source pilots in `build/collective/stages-source-01`
have 17 sessions, 4,965,352 edges and trace digest
`d626534c2444bac87ee56f82cbfbb51f73b449162421f94f85ef602457e67c50`.
Select the four explicit suites
`stages_small stages_controls stages_panel stages_scale`.
Budget 5 million chip edges each for RTL and the
existing guard-03 functional gates, plus the two
fresh source traces needed for those comparisons.
Use one active replay, at most four simulator
processes. Verify mode and partition fields separately
and require all other source values to agree. Include
the timing error. No board work.

### Result at both digital cuts

`stages-01` on clean `d8d1c9df` passed all four suites.
The 17 source identities and total above agree exactly.
The separate RTL and guard-03 functional gate JSON files
also agree byte for byte, including the deliberate skew
failure. Their result digest is
`e897bd456a8aa6fc7e167158a4a06db7cdce8152b765077542050e87e2149635`.
Reconstruction checks all assumed inputs at every edge.
This is a digital model comparison with independent
installations, parallel host scripts and ideal resolved
nets. It says nothing about a particular physical board.
