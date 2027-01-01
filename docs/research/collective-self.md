# What if the guard listens to itself?

[With an external waveform](collective-cycle.md) a
single guard cannot swap two phases and fix a third,
regardless of spare time or spare phases.
[Two guards](collective-feedback.md) overcame that
restriction. The self-inhibition in [repeated
arbitration](collective-arbitration.md) suggests a
different route. Try turning the **last two clocks
of a pulse** into a genuine register, with only
one repeated guard doing the computation. Test
the limits of what two other ordinary TX programs
can put into this register.

## The proposed machine

Use a frame of K positions, each w guard clocks, w≥2.
The observer has stride P=Kw. Its LOW sinks Y, HIGH
releases it. Require B high **and** Y low. On Y
combine this observer with an external TX. At every
position program one of the following.

* Shut B, so there is no test.
* Release B for just the designated tick. Let only
  feedback pull Y low.
* Release B there and also force Y low externally.

All other ticks keep B low. Choose the stride by the
two normal duration fields and provide spare credits.
An event at raw h pulls Y low through h+P+1.
Its next eligible test is h+P. The guard can still
see its own low. If it misses, by h+P+2 that
particular feedback is gone. This is why w=2 might
work even when the HIGH phase is long.

State i means a hit at position i in the previous
frame. State ⊥ means no hit and eligible throughout.
Let U be the set of open positions and F the subset
that are forced. Predict this exact update.

    ⊥      → first F
    i in U → i
    i out  → first j in F with j>i

An empty search returns ⊥. The whole frame should
use one credit unless the result is ⊥, when it uses
none. Consecutive frames should obey the same law
without a reset. A state that moves downward in
the numeric order must therefore miss at least one
credit relative to the frame count.

## Conjecture before testing

With K−1 live labels and **a single empty phase at
position zero**, expect the full transformation monoid
on K−1 letters. For any prescribed function f, the
vector of minimum missed credits, starting once at each
i, should be exactly [f(i)<i] simultaneously. Try
independently increasing every coordinate by any
nonnegative number. Include noninjective f and count
all the frames, even ones with no tests.

1. Shut i, keep all other phases open and force j>i.
   This moves i to j. To move i downward first shut
   only i with no forces, then open everything and
   force just j. Starting with no occupant at ⊥, the
   second action moves it from there to j. No other
   occupant changes. These are abstract programs
   acting on **all** possible inputs.
2. For each nonempty fiber of f choose as representative
   the largest source at most its target, or the largest
   source if all exceed the target. Merge directly into
   that representative. A fiber with only downward
   requests can pay its one common miss at the end.
3. Route the remaining partial injection. Start from
   the end of a path in a hole. For each nontrivial
   cycle park an element destined to move downward
   in zero, move predecessors into the newly empty
   positions and finally move zero up. If this works,
   expect at most twice as many frames as input labels.
4. To add independent losses, send i to ⊥ for that
   many frames and then back to i before doing any
   merging. One might shorten this by not restoring
   every label before the next excursion.

### Why exactly one spare?

With every phase occupied, an injective update on
K states must leave at most one closed position.
If ⊥ is occupied there is one vacant active phase.
A force moving ⊥ elsewhere must collide unless
a new phase becomes vacant at the same time.
Look at the map assigning the current vacant name
to ⊥. Try to prove this transports every name
unchanged along **all** full-rank paths. Include
panels that contain ⊥ and any encoding of labels.
The interesting converse asks about the size of a
permutation group on persistent states, even with
arbitrary-length programs and intermediate panels.
A last noninjective word cannot help a reversible
result. Compare this with an unused *logical* state
in an otherwise rotating machine.

## The two-bit inputs

Also try a table of many functions selected by the
union of independent request bits. The gate B is
active high. The shared Y is active low. More
vetoes can shut entries of U or insert forced
positions. Determine the cost of conditional
routing and the charge constraints on reversible
and irreversible operations. Does the exact price
above force an algebraic limitation on programs
with **equal** schedules and **equal** bills for
different choices? Can a fixed-cost transformation
nevertheless be universal for real-time processing?

## Size and implementation

At ordinary clocks take w=4, one TX bit per phase.
K up to 128 fits a stride through 512. Give the
clock TX an extra pad masking both LOW and boundary,
and just one HIGH cycle. On Y use a three-clock
veto and one released boundary. With an exact clock,
test robustness to a fixed TX displacement on Y
and current-or-previous feedback.

At twice the clock use four TX ticks per **two**
guard ticks. Try K=257 and P=514, both duration
fields maximal. This would give a whole byte of
states. The first of the two guard samples should
either see a test or a closed position and the second
always a closed position. Try sample offsets 0,2
within each four-tick TX cell, with a separate B pad
masking only the HIGH phase. This should let inactive
sources park and finish with both pins released.

Do not assume one transfer will suffice. One pair
of TX ports has room for exactly **255** frames
of 257, before any input and output programs.
An operation needing 512 frames exceeds this bound.
Check if extra transmitters can jointly sequence
the long program without changing the receiver.
Seek a sharper bound for permutation and general
synthesis. Measure where the cost comes from.
A one-guard program still needs offers, setup and
observation.

## Scope

First derive invariants and compare an independent
simulator of raw pulses with exhaustive small finite
state programs. Try kernel checks, explicit compilers
and a useful example with private selection. Use
the [existing limits](collective-protocols.md#initial-allocation)
and fresh tags, at most 30 minutes single thread for
search, 1.9 million live states per partition,
100 million raw guard ticks and 100 million abstract
transitions. Decide on source and gate cases after
the host checks. No change to the hardware. This
does not require power-up writable feedback memory
or a new instruction.

### An induction that would avoid separate graph machinery

Let X list distinct occupied source labels with targets
f(i)>0. Protect all positive labels outside X. Aim for

    length + [0 in X] ≤ 2 |X|.

Delete any settled label. If a target is absent from
X, move its source there and delete that source.
If distinct i<j have the same target z, move j to i
when i≤z<j and i to j otherwise. Exactly the residual
downward debt should remain in either case. A move
from zero always goes upward in one frame.

The remaining case is a fixed-point-free permutation
of X, which excludes zero. Park its largest label x
in zero in two frames. Some y<x has f(y)=x.
Move y to x in one frame. Continue with zero in
place of x and delete y. The new list is shorter
by one and its allowance is smaller by three.
The only labels whose previous identity is ever
sacrificed are the zero scratch phase and ⊥.

### Other clocks worth tracking

In the [winner protocol](collective-arbitration.md#additional-outputs-at-the-same-cost)
a late or early pulse counts as one. The phases
nevertheless give three states, off, early and late.
At width two with one prior tick of feedback, a
guard can see through the next tick as well.
Check the width-two assumption against the **actual**
last two pre-edge clocks. For larger periods prove
phase, high/low timing, the last fetch and the
conditions under which feedback has gone away.
A proof for a sequence of actions without a source
that can emit them would leave the question open.

## Minimum charge vector in the frame model

[Problem.compile](../../Pinwheel/Collective/SelfClockCompile.lean)
proves the induction above for all finite lists of distinct
positions, including lists that already contain zero.
[Maps.lower](../../Pinwheel/Collective/SelfClockFrame.lean)
proves the converse for **any** program, using the actual
transition including a return from ⊥. Thus on positive phases
1 through N in K=N+1, a word of at most 2N frames realizes any
function to these phases with the vector of missed hits
exactly [f(i)<i]. This is pointwise least over the entire
space of programs. A frame does not see the input label.
Every starting phase runs against the **same** masks.

The elementary reductions are in
[Move](../../Pinwheel/Collective/SelfClockMove.lean),
[Fiber](../../Pinwheel/Collective/SelfClockFiber.lean)
and [Cycle](../../Pinwheel/Collective/SelfClockCycle.lean).
Single-thread checks `selfclock-proof-01..05`. The theorem
counts missed **events**. It still needs the physical tick
invariant and evidence that ordinary TX programs can supply
the masks.

### A sharper target for equal bills

If the final answers are distinct, every prefix preserves
all labels. At most one can be at ⊥ after each frame and
none after the last. Therefore the sum of the misses plus
one is a lower bound on nonempty length. For an identity
with prescribed charges, send each indebted label off in
increasing order. On the frame that forces the previous
one back, shut the next larger one. This would attain
the bound. Try to establish how close permutations can
come. In particular at one miss per label the width of a
byte implies a minimum of 257 frames, already two beyond
the 16-bit transfer limit at K=257. Compare exact charges,
equal schedules and simply computing a value.

## Exactly one empty phase

[Rigid](../../Pinwheel/Collective/SelfClockRigid.lean)
checks the converse. Label each occupied position by its
number. If the off state is occupied give it the name
of the sole vacant position. This describes **any**
K-element subset of the K+1 positions up to renaming.

A forced position j recaptures label j on any separated
step. If j was occupied it retains that label. Otherwise
the label was off. The first force must be j since any
other forced position was already occupied. So a later
jump from i to j would merge two labels. The only
possible change of a named label is to go off or come
back to its own position. Separation at the end implies
separation throughout, since a merged state never splits
under a common program. Thus every permutation
on this subset is the identity. The Lean statements
`rigid` and `full` respectively allow ⊥ in the panel,
or require active states at both ends. Checked as
`selfclock-proof-06`.

For K≥3 this is a sharp transition from **no**
nonidentity permutations on K states to **every**
transformation on K−1. Using all K+1 is even stricter.
A permutation on all states cannot contain a
noninjective frame. Any force merges the off state
with the first forced position, and without a force
any closed position merges with off. This argument
assumes fixed programs and continued credits. A host
branching on stop time or treating remaining credit
as extra state is a different machine.

## Shared execution proof to attempt

The [guard clock](../../Pinwheel/Collective/GuardClock.lean)
has the correct counter and polarity of the guard.
Its existing output waveform sinks on HIGH. Try
generalizing just its one-step proof to arbitrary
base pins. Specialize the old theorem and continue
checking its downstream callers. For LOW with a sink
on pin zero and HIGH released, track a triple

    (q, b₀, b₁) at raw t
    q = number of raw ticks to the next test
    b₀, b₁ = sink enables at t and t+1.

At t+2 the topology of the countdown forces the
output to equal [1 ≤ q ≤ LOW+1]. Advance the
countdown using the **old** b₀, shift the two bits,
and count the credit on a successful test. First
prove this while there is still one spare credit
and then check the different final pulse. Try a
closed-loop lifting rule for arbitrary finite
networks of these triples, as the
[arbitration](collective-arbitration.md) circuit
uses both of the same two feedback ticks.

For frames the desired invariant at the start is
q=wi with b₀=[wi+2 ≤ LOW+1], b₁=[wi+1 ≤ LOW+1].
Use zero and two false bits for ⊥. For the renewed
loss circuit use q=4 or q=5 with two true bits
and the same ⊥ for an active participant. Keep the
source's exact raw waveforms as hypotheses, test
their realizability separately and require digital
gate replay on the strongest examples.

### From a sampled Ready execution

[Profile.advanceWith](../../Pinwheel/Collective/GuardClock.lean)
generalizes the earlier single clock theorem. The
needed spare credit is at the HIGH-to-boundary
transition. All other steps allow zero **logical**
credit after the last hit, while the hardware may
still show one. The old `advance` statement is
unchanged.

* [Start.blank](../../Pinwheel/Collective/SinkStart.lean)
  gives the empty state after the initial LOW and
  two misses. It assumes the fetch and the specified
  pins around START.
* [On.step](../../Pinwheel/Collective/SinkClock.lean)
  proves the three-component recurrence and its
  charge on a raw match.
  [On.normal](../../Pinwheel/Collective/SinkPulse.lean)
  proves every pin value from two ticks past the
  hit up to and including one tick past the next
  eligibility. A nonfinal hit at raw t begins
  sinking at t+HIGH+3 and holds for LOW+1 ticks.
  `On.fade` proves that two successive misses at
  the renewal window give the empty state.
* [On.last](../../Pinwheel/Collective/SinkFinal.lean)
  covers every HIGH setting including one.
  The terminal hit has just one tick of LOW from
  the fetch, followed by the configured idle pins.
  [Sink.read](../../Pinwheel/Collective/SinkDrain.lean)
  locates the BUSY fall precisely when every test in
  the drain succeeds. Its stronger premise can be
  weakened to just the eligible tests by `drain`.

Local checks `pulse-clock-01..02` and `sink-proof-01..06`.
No change to execution semantics. Each theorem is
about an ordinary unbounded guard at PC 0 in a runtime
execution, with the stated credits. A timing assumption
on the inputs is still a hypothesis until discharged
by the wiring and other programs.

## Program to one reply

[Wire](../../Pinwheel/Collective/SelfClockWire.lean)
requires a test of B high and Y low at each possible
phase, with Y pulled down by the union of the external
veto and the guard itself. Tests at intermediate ticks
must fail. [Apply](../../Pinwheel/Collective/SelfClockApply.lean)
proves the update for the whole frame, iterating a
[first-force search](../../Pinwheel/Collective/SelfClockFind.lean).
It composes for any finite list with its exact bill.
No estimate on the fraction of successful tests is
needed to compose two words.

[Problem.program](../../Pinwheel/Collective/SelfClockRead.lean)
starts an empty guard with L+2 credits. Feed a
single initialization frame forcing i, run the same
L frames on every input, and open the drain. Write
T for the tick after those L+1 frames. A result j
and r misses give the following single BUSY fall,
where HIGH counts actual ticks.

    T + j W + r P + HIGH + 3.

Subtract T+HIGH+3, take quotient and remainder by P,
and divide the remainder by W. This recovers both r
and j from just one timestamp. Conversely a missed
credit can change what an uncorrected reader infers
by **an entire period**.

[byteTable](../../Pinwheel/Collective/SelfClockByte.lean)
sets LOW=HIGH=256, W=2 and P=514. Label bytes by adding
one. For any table on these 256 values it gives a common
word of length at most 512 and the correct reply under
the pin and credit premises. `driven` suffices to check
the contact relation on real two-bit inputs. The
observer's entire image is `402c00000047fff9` then
`0000000000000002`. The workload is in the *timed
input*, including the table. Budget two full periods
in the drain for the minimum bill. There can still be
a final HIGH delay before completion.

`selfclock-proof-07..11` checked this chain. The guard
execution and sampling rules are in the theorem.
Generation of the inputs by TX remains a separate
obligation. The theorem does not claim that one 16-bit
transfer holds every table, or that this is an efficient
replacement for ordinary RAM.

Try a stronger construction than independent billing.
A [collective switch](collective-switches.md) can aim
to implement f and identity together, using one changed
test per moved label and the very same minimum miss
vector on both branches.

## The cost of prescribing delays

[Switch.bill](../../Pinwheel/Collective/SwitchCapacity.lean)
counts misses across all hypothetical starts of
**one** program. If the final phases are live and
distinct, two starts cannot use the same state
after any prefix. So at most one can miss per
boundary, and no one can miss on the last frame.
For L frames and a bill δ this proves

    Σ δ(i) ≤ max(0, L−1).

[Switch.optimal_wait](../../Pinwheel/Collective/SwitchStagger.lean)
achieves equality on the identity for **every**
nonnegative vector. A positive debt of t+1 for i
costs a shut at i followed by t more shuts. Use the
first shut also to force the previous debtor back.
[Wait](../../Pinwheel/Collective/SwitchWait.lean)
checks that increasing order prevents either action
from interfering with the other. End with a final
force. The construction takes one frame if nobody
owes anything. Then the empty word works too.
Local checks `switch-proof-13..15`.

### Is there any time for computation at capacity?

Prediction for phases 1 through N at K=N+1. If the
sum of the bills reaches the upper bound, the only
permutation is the identity. Every internal boundary
must then have a waiting input at ⊥. If another
input occupied zero, shutting zero would merge
these two. Zero could **never be cleared again**
and no result is supposed to end there.
Try adjoining a ghost label at zero. First force
zero to stay put without changing the action on
other states. If the actual computation never uses
zero, apply the full-panel rigidity theorem with
this extra label. Expect a nontrivial permutation
of the positives to need at least Σδ+2 frames.
Check when this stronger bound is attainable and
whether several disjoint cycles require more slack.

## A permutation needs a free boundary

The prediction holds. [Switch.slack](../../Pinwheel/Collective/SwitchTight.lean)
proves **L ≥ Σδ+2** for any nonidentity permutation
on 1 through N with K=N+1, regardless of the bill.
[Spare](../../Pinwheel/Collective/SwitchSpare.lean)
formalizes the ghost input argument. Protect zero by
opening its gate while preserving the old set of
forced positions. Shutting zero in a frame with
an input at ⊥ would send zero and ⊥ to exactly
the same result. If all internal boundaries have a
waiting input, work backwards from no final zero.
All intermediate states avoid zero and this change
is invisible. Then use
[the full-panel theorem](../../Pinwheel/Collective/SelfClockRigid.lean).
Local checks `switch-proof-16..17`.

It is sharp for swapping two phases a<b. Shut b.
In the next sweep force zero, shut a and force b.
Finally shut zero and force a. All other labels stay.
Only b missed, so three frames attain the bound.
For instance, compared with delaying every label
of a full byte just once, a nontrivial permutation
with that same bill needs **at least 258 frames**.
The theorem concerns a single untouched register,
no re-encoding, and specifically the empty phase at
the beginning of the sweep.
