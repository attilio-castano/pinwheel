# Alternating banks on the shortest waiting cell

Opened at `086d8ac9`. Generalize the
[window experiment](collective-options.md#reuse-the-strobe-proof).
Does a two-phase interaction have a precise reusable
clock contract for both computation and emptying?

## Target

Two banks A and B. Each vertex is a short waiting
guard. Mark selected B vertices by initial pulses.
Alternate A and B every four clocks. At each update
a vertex pulses four clocks later **iff** its own gate
is open and **none** of its predecessors is pulsing.
The time-varying gates may themselves be shared passive
offers. No vertex has to materialize an input vector.
A pulse in the other bank suppresses a test on its net.

For N rounds give every guard N+1 credits. Execute
one more A step on the blank and require it not to be
the (N+1)st successful match. That leaves a final hit
on every guard. Charge startup, both ticks of the
aperture, quiet gaps, timing of the blank and the
change of frequency. Test these predictions.

* Negative samples require both ticks low on at
  least one input. A high at the leading tick is
  enough to preempt the second test.
* Begin B clearing at E+7 and A clearing at E+9,
  where E is the A blank. Each bank now runs
  at period four. The **waiting** assertion at u
  should already imply the driver is released at
  u+2, which is exactly the opposite sampling time.
  Include the single-tick final pulse and idle tail.
* For c successful data tests (including any at
  the blank), expect a BUSY fall at E+11+4(N−c)
  on B, E+13+4(N−c) on A. Can this prove the same
  earliest index as the interactive binary protocol?

Try to prove these properties for actual Ready guard
executions from accepted command and pin contracts.
Be explicit about anything left to the caller, especially
clock and data generation, sampling, echoes shared by
several receivers and host service. Maintain the
[local limits](collective-options.md#proposed-pin-experiment).
Any new executable panels need their own comparison
and budget. Keep the candidate fixed.

## Result at the guard interface

[Machine.go](../../Pinwheel/Collective/AlternateLaw.lean)
proves all three predictions for arbitrary finite banks,
wiring and time-varying gates. The proof does not need
a bound on fanout. Where several logical vertices
refer to the same execution the assumptions must hold
for it simultaneously. `flags` observes bit zero on each
source. All three outputs of this word carry the same
pulse. Each physical output can belong to only one
resolved net. These conditions and the finite number
of available pins matter to realizability.

* [Tick](../../Pinwheel/Collective/AlternateTick.lean)
  proves the two-clock output, including a test taking
  place four clocks after a prior hit. The earlier
  [finish lemma](../../Pinwheel/Collective/StrobeClear.lean)
  also works at duration zero. It gives one final
  output tick, a transition from busy to completed
  and released pins from the following clock.
  [Boot](../../Pinwheel/Collective/AlternateBoot.lean)
  initializes a selected B vertex with the pulse
  produced by the command itself. Issue the command
  eight clocks earlier to leave it unselected.
* [Layer](../../Pinwheel/Collective/AlternateLayer.lean)
  uses the two raw samples and the wired NOR of the
  incoming pulses. This is equality on *both* input
  pins. The step lemma allows the second sample to
  differ after a successful first hit.
  [Frame](../../Pinwheel/Collective/AlternateFrame.lean)
  computes the remaining credits.
  [Train](../../Pinwheel/Collective/AlternateTrain.lean)
  composes the two layers and the extra A step.
* [Drain](../../Pinwheel/Collective/AlternateDrain.lean)
  and [Clear](../../Pinwheel/Collective/AlternateClear.lean)
  implement the frequency change. A waiting guard at
  raw u has released pins at u+2 by definition of the
  sampler pipeline. The single final pulse ends early
  enough for an already completed guard to have the
  same property. Thus B's release gives the *current*
  clearing hit of A. A's release gives the *next* hit
  of B. Only the initial B hit requires a separate
  release argument. It follows from the shape of
  the A blank, even for an A guard firing there.

[Options](../../Pinwheel/Collective/AlternateOptions.lean)
uses a vertex for every option, an echo for each group
and one returning guard per group. For any nonempty
initial set of returning pulses, the first test sees z
low. All later tests reproduce the decision recurrence.
[Report.answer](../../Pinwheel/Collective/AlternateReport.lean)
proves the post-edge fall at T+8N+13+4r, with r the
exact index from [the conversation](collective-formulas.md#yes-at-these-dimensions).
Simultaneously the state net at T+8N+1 gives the
existence result.

These are results on Ready executions conditional on
the raw input equations, the timed commands, the quiet
gaps, both clearing inputs high when the opposite bank
is released, a final HALT, released idle and no restart.
The observations are sampled pins. To recover from
FIFO replies one still needs the transmitters, clocks,
host service and input synchronization.

### Next layer

Use the existing unguarded [transfer theorem](../../Pinwheel/Collective/Span.lean)
to derive data and mask waveforms from accepted transactions
and service hypotheses. Seek a single proof for the three
duplex low lengths, the fast transmit-only mode, the two
clamp phases and the RX shift by one symbol. Include
the first and last windows and arbitrary positive N.
Keep the control comparisons and the same resource limits.

## From commands and connections

[Wiring.report](../../Pinwheel/Collective/AlternateConnect.lean)
now gives **both** outputs above with T = t+2. Here t is
the first TX reservation (350 in the experiment, relative
to the start of the runtime script). Allow any nonempty
set of participants, k requirements and m options, with
one fixed option designated to share a wire with demand.
Every owner sends the same kind of stream per lane.
Timing alone determines the role of that wire.

1. [Supply](../../Pinwheel/Collective/AlternateSupply.lean)
   starts from accepted START at least eight clocks
   before t, a blocked boundary until t, prefix deadlines
   on accepted TX, RX space at reservation, and the
   final HALT and quiet condition. START and the waiting
   interval imply empty consumed and captured histories.
   The three duplex words have low lengths 1, 3, 5.
   [Wave](../../Pinwheel/Collective/AlternateWave.lean)
   derives release bits at every needed position including
   the boundary. Pin zero carries a grant and the other
   pins carry two copies of a clock mask.
2. On each eight-clock cycle (positions 1 through 8),
   intersect the releases of two masks, 2–7 and
   {1, 2, 3, 8}, to expose 2–3. The other mask exposes
   6–7. Each net also has an initially released
   [clamp](../../Pinwheel/Collective/AlternateClamp.lean)
   starting on the blank at E+6 or E+4. This suppresses
   spurious contacts when all TX stop driving, then
   releases one tick in four to clear the guards.
   [Phases](../../Pinwheel/Collective/AlternatePhases.lean)
   verifies startup, aperture, gaps and takeover.
3. [Nets](../../Pinwheel/Collective/AlternateNets.lean)
   proves the two thresholds from the actual outputs
   of the participants. Every owner sends the extra
   zero at the blank. [Wiring](../../Pinwheel/Collective/AlternateWiring.lean)
   uses the same net in A and B. In each group the
   outgoing detectors and echo pull down when a
   particular *selected* pin is enabled. This permits
   the three pins of one echo to serve three different
   groups. [Show.onPin](../../Pinwheel/Collective/AlternateLayer.lean)
   proves equality for any selected pin at the aperture.
   Wiring also covers the shared mask on both inputs of
   different guards and the independent copy on z.

This leaves the exact digital pin equations, the number
and placement of physical drivers, command acceptance
and service to the caller. Sharing an execution imposes
all its hypotheses simultaneously. Echoes and clocks
must still fit the physical pins. Nothing here claims
a skew allowance. Next connect the synchronized RX
samples to the exported FIFO bits of a drained transfer
and verify the assignment decoder.

## At the receiver

[Wiring.assignment](../../Pinwheel/Collective/AlternateAssignment.lean)
is the combined result. With two options, return the index
and a plan using **only** a timestamp and the calling
station's own exported bits. The conclusion `Solves`
includes minimality, the exact failure sentinel N, and,
on success, a waiver by some participant or unanimous
approval of the returned choice at *each* requirement.
The proof quantifies over every station. Ties and waived
items use the same choice at each station by
`Station.pick`.

* [Export](../../Pinwheel/Collective/AlternateExport.lean)
  takes any **successful** RELEASE after the last fetch.
  The ledger just before that edge contains the popped
  RX bits in order. Retention plus no restart rules out
  losing the record to an earlier release. Both the
  shifter and RX queue must be empty. The bits are
  exactly the captured history at the last fetch.
  [Samples](../../Pinwheel/Collective/AlternateSamples.lean)
  identifies every bit from the raw input, including the
  two sampler stages.
* For the index alone, [Prefix](../../Pinwheel/Collective/AlternatePrefix.lean)
  gives r+1 zeros and N−r ones on a low-length-five
  receiver connected to the feedback net. The count of
  zeros minus one is r, even for failure. These are the
  raw **release** bits. The Python checker additionally
  inverts its `live` copy to talk about pull-downs.
* For the plan, observe the first BUSY fall starting
  at t+8N+11, four ticks before the earliest possible
  fall on an echo guard. [Timestamp](../../Pinwheel/Collective/AlternateTimestamp.lean)
  shows the observation exists and is unique. Recover
  r by subtracting t+8N+15 and dividing by four. Each
  station listens on its slow transmitters to the
  resolved approvals for option one. Low lengths 1,
  3 and 5 read row j at t+8j+7, +1 and +3 respectively.
  For length 1 **use bit j+1**, skipping the startup
  sample. All the needed bits exist even on the last
  row. [Votes](../../Pinwheel/Collective/AlternateVotes.lean)
  also works for more options, recovering every
  non-paired approval individually.

This covers interleaved pushes and pops satisfying
the ledger hypotheses. It does not certify a host
driver, individual packet serialization, the actual
external clock or a pad. The
[experiment](collective-options.md#source-result-and-replay-choice)
exercises specific host scripts separately.
