# Can the decision be a normal data word?

The [working ballot](collective-echo.md)
intentionally times out for no. A reader
must know the program, trust the status
flags and check that its own commands
succeeded. Can we guarantee ordinary
completion instead and store the decision
in RX? Try a lower bound that can guide a
designer **before** they write code.

## What to compare

Keep the [challenge assumptions](collective-showcase.md#the-demonstration-to-build).
Give the honest voters arbitrary computation
between observations. Retain the physical
limit of a wired OR of low enables and the
sampling discipline of a successful single
stream. A voter can choose a program, lane
and length from its identity and input. Its
decision can use any function of those
parameters and its fixed-length record. Do
not give it a timestamp or a host decision.
Check the following possibilities.

1. A selected wire has one other writer.
   Can that writer fake **any** history of
   captures even if the times adapt to
   earlier data? Check precisely when it can.
2. A voter drives its own receive wire as
   well as another device. Can those drivers
   exchange the role of fault while preserving
   the transcript?
3. More wires. For a fixed choice of receive
   lane per device, count which transmitters
   can force each voter. Compare with a
   choice that can change with the proposal.
   Account separately for local feedback and
   the second input. Keep the earlier result
   about [two banks](../../Pinwheel/Collective/SevenRX.lean)
   with its more general choice of sampling
   times.
4. If ordinary recording is impossible or
   expensive, can a small change to the
   observation alone make it possible? Seek
   a constructive counterexample to the
   strongest plausible lower bound.

Keep the [comparison limits](collective-language.md#comparison-contract)
per proof or finite check with fresh `record-*`
attempts. Use Lean Init or Std and a single
proof thread. No changes to the chip or entry.
Price a digital demonstration here before
starting one. Preserve failed hypotheses and
the original reliable and split votes.

## Every voter must switch

Here is a necessary condition for a successful
seven-device construction under this model.

* Every voter must use **both external lanes**
  and change its recording lane with its vote.
  Not even one can stick with the same choice.
* No voter can drive either input it listens
  to. Each selected wire needs at least two
  other potential writers.
* A wire used to record a no voter's result
  can **never** be used to record a yes
  voter's result, even at another voter.

Thus two voting wires are impossible for this
kind of record even without specifying who
drives them. These are statements about
fixed-length records at a common deadline.
The first [two-bank obstruction](../../Pinwheel/Collective/SevenRX.lean)
uses a different argument. It does not require
causal sample selection. The actual
[terminal-status programs](collective-echo.md)
use another kind of memory and still work.

### What counts as a record

There are seven participants, one possible
fault and any set of fixed wires. A tick
combines the low contributions by OR.
On each wire a fault may sink or release
independently. It can always imitate an
honest device. For proof it suffices to
consider histories with one designated fault.
In particular it can do exactly what its
program would have done.

Two inputs per voter, any number of outputs.
Each participant picks its record lane and
number of captures from its vote and identity.
The latest raw sample can influence whether
it is itself kept. For each tick keep at most
one copy of that wire's current bit. Allow
arbitrary computation using the whole past
and **even the whole present row** at capture.
Require the count at deadline to be the same
for all legal runs with this local input.
The final function gets the captures, identity
and own proposal. It cannot also inspect a
status bit, sample times, or the other wire.

This is an abstract information bound.
For the entry's intended single stream an
ordinary successful completion uses a fixed
RX lane and count for a given local launch.
At most one bit is taken from a sample.
The second sampler shifts the capture
timeline by two. For a pilot, first check
whether the sampling decisions meet this
causality convention. No general refinement
of the hardware to this adversarial model
is asserted.

### Proof in four moves

1. [Two possible faults](../../Pinwheel/Collective/SevenTranscript.lean).
   Let i be the only dissenter. In a fault-free
   execution i **must** lose. One possible world
   designates i as faulty and the rest agree.
   Another designates j as faulty and i is
   honest. A third voter sees exactly the same
   thing. This argument still works with extra
   lows both i and j are able to drive. Now
   clamp i's chosen lane with j. If the record
   is constant, unanimity on i's proposal would
   force i to decide its own bit. It still does
   so here. Therefore i cannot be a co-driver.
2. [Wait for a taker](../../Pinwheel/Collective/SevenCapture.lean).
   What if j is the sole writer? In a unanimous
   run it can reproduce the dissenter's entire
   record. Offer the first desired bit until
   taken, then the next, and so on. Any skipped
   cycle preserves the next bit to offer.
   Even if taking depends on the current bit,
   the fixed count by the deadline forces the
   record to fill. All actions can be chosen
   recursively on the past. No access to a
   private capture notification is required.
   This is why the single-writer obstruction
   also covers adapting the sample times.
   If the lane is private, [reconstruct](../../Pinwheel/Collective/SevenPrivate.lean)
   every local action from the other input,
   using local determinism. Even **recording
   its complete history** falls under the same
   argument. Two private inputs cannot work.
3. [Count the writers](../../Pinwheel/Collective/SevenOwners.lean).
   Say j can force i for b if j can clamp a
   wire leaving a constant record when i
   proposes b. Clamping all of j's wires at
   once proves it cannot force opposite
   proposals at two different voters. Any j
   usable for both colors belongs exclusively
   to one voter. Call that voter an owner.
   Suppose some owner has **two** such writers.
   With r owners at least r+1 writers are
   reserved. Hence some voter is outside the
   owners. That voter needs two writers of
   each pure color. Therefore r ≤ 2. Of those
   four writers some writer is itself outside
   the owners, so it needs two more of its
   color apart from itself. Its color has at
   least three. Now r ≤ 1. Both colors must
   have at least three by the same argument.
   Six plus the two reserved writers is eight.
4. [Apply the count](../../Pinwheel/Collective/SevenSwitch.lean).
   If the exposed wire is the same for two
   proposals anywhere in the network, its
   two writers can each force opposite colors.
   The voters must coincide by agreement, then
   the count rules it out. A private receiver
   always exposes the other input, so changing
   to a private lane cannot help.

Try `LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenSwitch`.
This part has only six build jobs including
setup and uses Lean Init. Local
`record-proof-01..05`. See `05/joint.log`
for the axiom checks. It remains to ask
whether **more** wires with switched lanes
could ever suffice.

## Every wire needs a second listener

Now require local determinism for **every**
honest participant. For a given bit and local
input history, the next drive is fixed. Even
a record decoded with knowledge of that history
would not help the following witness argument.

Suppose only i hears wire w. Let i be the sole
dissenter again. In one run a writer j clamps w.
Everybody must follow i because the constant record
forces i's own bit. In another, i is faulty and
copies all its actions from that first run.
Nobody else can tell. Yet all six honest votes
go against i. [`Wired.witness`](../../Pinwheel/Collective/SevenWitness.lean)
makes both histories and checks each possible
writer. Only one participant has the freedom
to misbehave in each history.

Call the wires selected on proposal b its color.
Now even the **writers** for the two colors are
disjoint. Otherwise one clamped wire of each
color would force opposite decisions. Having
two listeners lets us choose different people.
Each color has at least three possible writers.
Take any writer and ask which wire it records.
That needs two other writers of the same color.
So at least one group has exactly three. Local
`record-proof-06`.

### A sharper test

Can the last layouts work with a switched
receiver? Try a common clock and, after each
tick, mentally finish the record with low
samples. What would this predict? One writer
can force that continuation on all wires it
drives. Check if two observers with different
inputs but a shared writer can ever change
their prediction together. Then test a wire
all of whose listeners choose it for recording.
On the entry, a successful RX bit cannot affect
future sends. Try changing a sample exactly
when **every** listener is recording. State
this extra restriction separately. Do not
assume a generic state machine must ignore the
data it has just learned. Retain the earlier
proofs even if they give a weaker bound.

## Two ways to force the outcome

At any prefix, suppose one writer starts clamping
everything it can drive from now on. For any listener
recording one of those wires, the unseen part of
its record fills with lows. The future number of
samples follows from the fixed width. Future sample
**times** need not be known. Call the resulting
common decision the prediction. At the empty prefix
it is the listener's own bit. At deadline it is
the actual answer. In between, advancing one tick
can only change it by **saving a high** at that
listener. See [Saved.quiet](../../Pinwheel/Collective/SevenPrefix.lean).
A low is encoded as true in these proofs.

* **Two voters, different wires, a shared writer.**
  Suppose both propose b and record those wires.
  To predict the effect of the next tick, try a
  second possible tick with just the first wire
  pulled low. The first voter's prediction stays b.
  The second voter sees exactly the same two inputs
  in either tick. Neither its recording wire nor
  its other input can be the perturbed wire, by
  separation of the colors. Hence its prediction
  matches in both futures, even if later control
  and samples diverge. Agreement keeps both at b.
  [Online.pairAll](../../Pinwheel/Collective/SevenJoint.lean)
  allows feedback of saved data.
* **One wire, all its listeners recording from it.**
  Add a restriction. On a clock saving data, each
  controller knows the time, the save event and
  the other pin, but cannot use the saved value
  for future actions. Whether to save must also
  be independent of that current value.
  [Separate.advance](../../Pinwheel/Collective/SevenBlindSpot.lean)
  constructs a second execution. If any listener
  skips this tick, keep it. That listener preserves
  the prediction. If all save, force the wire low.
  The prediction again stays b. Nobody's control
  history changes. A second writer sees identical
  inputs throughout, since no writer can listen
  to this wire. Its decision carries b back to
  the original run by agreement.
  [Separate.cohort](../../Pinwheel/Collective/SevenCohort.lean)
  makes no periodicity assumption. It also covers
  a fault that copies the honest behavior.

Local `record-proof-07..10`, joint axiom check in
`10/joint.log`. Next test whether one admissible
history can meet the two hypotheses for opposite
bits. The second uses the extra control restriction.
Keep it explicit.

## No fixed-length raw result with isolated captures

There is always a clash, even with unlimited wires.
One color has three writers. Any two of them record
different wires. Each has to hear both others but
cannot drive its own input. So they have the third
as a common writer. For the opposite color there
are at least two wires, since any writer must
listen elsewhere. Pick one heard by at most one of
the three. [Wired.wedge](../../Pinwheel/Collective/SevenTrio.lean)
finds it.

Give that wire's listeners the opposite vote
and everyone else the first vote. In the
all-honest execution two of the three must
win by the first argument. All listeners on
the chosen wire must win by the second.
Designate each relevant writer as the possible
fault in turn and let it follow its program.
Some participant is honest in both descriptions
of that **same** run. Contradiction.

[Normal.impossible](../../Pinwheel/Collective/SevenImpossible.lean)
needs no bound on duration, wire count, output
fanout, local memory or decoding effort. It does
need seven participants, two fixed input taps
each, a known deadline, one possible fault and
wired OR of low enables. The proposals can
choose the program, lane and length. Each
honest decision factors through the fixed number
of data bits saved from its chosen lane. At
each local program either the samples are
isolated as above, or every capture fixes the
data level, as when a guard tests that lane.
A constant record cannot distinguish unanimous
from sole dissenter.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenImpossible
```

Thirteen jobs including setup. Lean Init. Local
`record-proof-11..12`, final theorem and helpers
checked for axioms in `12/joint.log`. This leaves
status, variable-length records, changing lanes
*during* the transfer, feedback from a saved bit
and intermediate host reads outside the conclusion.
The status ballot still has to assume that a
deliberate timeout can serve as a local no.

### Relating the bound to a program

Check two potential gaps before applying this to
the [machine](../../Pinwheel/Program/StreamingReadyExecution.lean).
The clock samples the **previous second stage**.
A controller could appear to use a captured raw
pin in either of the two intervening clocks.
Can it actually do so? Also, a program can
contain multiple stream instructions. Check what
the shared remaining count allows. Try deriving the
control restriction and single lane from the
execution functions, keeping any additional
hypotheses visible. Then use the same two taps for
one extra observation as a counterexample in a
different model. Keep that hypothetical circuit
separate from the competition chip.

[Machine.shift](../../Pinwheel/Collective/SevenLatency.lean)
factors every execution with an accepted START
and idle host clocks afterwards. Given a raw
history h followed by y then x, the final
state is exactly the one computed from h by
running two clocks ahead, then inserting x and
y as the sampler stages. The equation includes
both queues and every field of Ready state.
In these coordinates the next raw pair is
available exactly when it is first used.

[Machine.tick_blank](../../Pinwheel/Collective/SevenIsolate.lean)
erases only RX payload storage and partial data.
Counts, head, tail and used lengths still matter.
[Seen.control and Seen.tick_eq](../../Pinwheel/Collective/SevenSense.lean)
separate the two observations of the pair. Only
a WAIT guard result changes control. Given that
test, only a saved bit can still affect data.
Local `record-proof-13..15`, `15/joint.log`.
These are equations on the existing Ready model
with an idle host after START. They are not
gate or pad measurements.

### What survives a normal return

[Machine.single](../../Pinwheel/Collective/SevenLane.lean)
proves a program can **use** at most one stream
instruction after this START. While the remaining
count is positive, no stream can be behind the
program counter. The only way to advance past a
stream consumes that shared count. Later streams
can still be fetched and skipped. A pulse or a
standalone wait can still follow it.

Now align two successful runs, even with different
input histories and different lengths. Remove
[retried waits](../../Pinwheel/Collective/SevenPoll.lean)
and [clocks after completion](../../Pinwheel/Collective/SevenSuccess.lean).
A miss without expiration leaves only the residual
wait budget changed, apart from the live sampler
stages. A hit forgets that budget. Expiration
makes normal completion impossible. Each remaining
step matches the other execution at the same
place in its program. So both histories have the
same number of captures. With equal capture data,
**every field** at normal completion agrees,
including the queue contents and the counters,
apart from the two continually refreshing sampler
stages. This rules out using the final program
counter or queue offsets as a spare decision bit.
See [Machine.ordinary](../../Pinwheel/Collective/SevenAgree.lean).
Local `record-proof-16..20`, `20/joint.log`.
It remains to connect this to the two-wire view
of each participant and check the guard mask rule.

## The obstruction on Ready.step

[Setup.impossible](../../Pinwheel/Collective/SevenReturn.lean)
connects the results. For any installed programs,
counts, two fixed input taps per voter, output
wiring, queue depth and deadline, seven voters
cannot guarantee **both** of the following under
the challenge's digital faults.

* Every honest execution is in COMPLETED by
  the deadline.
* Every honest participant has a decision
  satisfying agreement and validity, even
  permitting arbitrary inspection of the
  stable local state.

The initial state is free, generation 1 with
transfer 0. Each program can depend on the
local proposal and identity. Accept START at
edge 0 and use only idle host clocks afterwards.
Every low must come from an allowed sink.
A faulty device can sink or release separately
on each connected net at each clock. Honest
output pins can even be mapped to enables by
an arbitrary local function of pins, identity
and proposal. There are no extra participants.

[The mask](../../Pinwheel/Collective/SevenMask.lean)
fixes a tested capture level or permits isolated
storage. [Port.compare](../../Pinwheel/Collective/SevenPort.lean)
relates raw taps to received data, reversing order
and complementing the active-low encoding.
[Port.Same.pins](../../Pinwheel/Collective/SevenControl.lean)
checks that the hidden sample cannot influence
future outputs. Putting the two live input stages
aside permits a stronger observer than the actual
status interface. A deadline-specific sample of
the live pads would be a **new** observation,
not part of the retained state.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenReturn
```

44 jobs including setup, local
`record-proof-21..24`, `24/joint.log`. The
terminal-status ballot still works. The theorem
covers the Ready program model with a particular
launch and host discipline. It neither proves an
RTL translation nor covers clocks on a board.
It does not require synchronized copies between
transfers or restrict a program to two words.

### A small change to test

Before changing the architecture on paper, try
two ways around the conclusion. Can a decision
that persists after idle release live in the two
sampler stages? Can a group avoid FAULT and still
provide a useful, though possibly busy, record?
For a hypothetical **ordinary one-bit result**,
characterize exactly which scalar functions of
the two taps can serve as a single observation
for the original yes-sinks topology. Then look
for the cheapest one in the existing circuit.
Keep the entry unchanged. Treat the observation as
hypothetical even if a pin fixture can emulate it.

[Setup.unstable](../../Pinwheel/Collective/SevenRelease.lean)
also covers live pad reads given one extra
condition. Suppose **every honest chip releases**
at normal return. Let the fault release too.
Two clocks later all live stages have been
filled with highs. A reliable reader even of
those two registers would then work with those
two values fixed, contradicting the result above.
This does not rule out a transient, externally
timed read or a new round of driving. Local
`record-proof-25`.

## Compare a pulse with a held vote

Try a [different use of the sampler](collective-aperture.md).
A no skips one stream and can listen early.
A yes pulses during HIGH and might still
hear itself after it has released. Check when
that can be a single common observation.
Try no timeout with nonterminal status first,
then require retention. Neither variant may
be described as an ordinary return on both
outcomes.

## The only one-bit observation

Keep the original direct yes drives, two
banks and one common contact. Permit each
honest voter to choose **any observation and
decoder** using its own identity and proposal.
Demand validity only under unanimity, agreement
always. Does this leave any freedom on split
votes?

[One.forced](../../Pinwheel/Collective/SevenOne.lean)
shows it leaves none. Write 1 for low. At 11
there must be an honest yes. This person sees
exactly what they see at unanimous yes. At 10
an honest no on the right sees exactly what
they see at unanimous no if one faulty device
on the left pulls low. Exchange left and
right for 01. At 00 everyone honest said no.
Agreement carries each of these decisions to
everyone else. The proof constructs a pair of
compatible elections for every reachable local
view, including when the chosen voter is the
sole dissenter.

`One.isolate` gives the converse. Whatever the
observation type, each receiver must distinguish
11 from every *other reachable pair*. That single
test suffices. A yes voter already knows its
own bank is low. A no voter must handle all
four pairs. For binary observations this fixes
the measurement up to complementation on
reachable inputs. For one common sensor, only
**two of the sixteen** functions work. These
are the existing `test.matches` and its inverse
(`One.bit`, `One.unique`, `One.comparator`).
This answers a question about the wiring and
the information, independent of the host and
whether a given machine can keep such a record.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenOne
```

Local `record-proof-33`, including joint axiom
check. Next test a counterfactual change that
routes the existing comparison into the receive
path of an unguarded stream. Check the sampler,
pins, normal completion, actual queued bit and
agreement at a deadline in Lean. Leave the
current implementation untouched. Compare to
a separate, explicitly labeled input adapter
in a digital fixture if useful. Limit any such
comparison to the same edge and attempt limits
as [the ballot](collective-showcase.md).

## Route the comparison into RX

**Design experiment only.** In the
[existing core](../../Pinwheel/Hardware/StreamingReady/Core.lean),
`waitReady` computes the predicate we need. It
controls WAIT. `inputBit` sees just one lane.
A guarded receive that tests both wires can
only capture **after a hit**, when both values
are already fixed. The missing operation is
*keep the result of the test even when it fails*.

[SevenSelector](../../Pinwheel/Collective/SevenSelector.lean)
defines an expression in the project's hardware
language. At the input to the receive shift,
select the existing comparison when this is a
stream, high guard is off and the mask is nonzero.
Use the existing lane selector otherwise. Mask 3
and expected 0 record the coincidence.

* `Route.old` proves the candidate expression is
  identical to `inputBit` on **every instruction**
  the old encoder can produce, on arbitrary inputs
  and register contents with that word loaded.
* `Route.separate` proves a nonzero mask with
  these other fields is outside the current
  encoding. The [assembler](../../scripts/streaming_ready_compile.py)
  rejects nonzero unused guard fields. A future
  assembler could lift that restriction for this
  operation with budget zero. No wider words or
  new storage would be needed for the proposal.
* `Route.compare` covers arbitrary nonempty masks.
  `Route.routed` connects the specific new input
  bit to the semantics below, either lane.
  No whole-machine hardware refinement,
  synthesis, area or critical path claim follows.

### A strict change in what fits

[SevenRoute](../../Pinwheel/Collective/SevenRoute.lean)
defines the experimental machine by supplying
the comparison as both candidate data bits
on an unguarded LOW receive. It calls `step`
on that state. The old second sampler stage
is about to shift out. Control sees no WAIT and
the next sampler stages still hold the real
inputs. `advance` and `state` track arbitrary
histories against a reference with one useful
bit. No other observation is needed. The first
version enabled LOW only. It released in HIGH
and reasserted in FETCH. `rebound` checks the
unexpected output enable trace `00111010`
on the original machine. Hold through HIGH
to make this one interval.

Preload a receive stream and HALT in each
device. Choose the enables from the local
proposal and use START count 1. As in the
short [status ballot](collective-showcase.md#seven-device-comparison),
that is 14 words and 21 setup commands overall,
one parallel launch, seven copies, two voting
nets and no intervening service. An ordinary
data reader now has to drain **one RX bit per
voter** before reuse. Changing a proposal can
cost another upload. These are logical charges,
not executed host transfers for the extension.

| LOW length | Honest yes drives | Raw contact | Compare and enqueue on edge | COMPLETED from | Honest delay |
|---:|---|---:|---:|---:|---:|
| 2 | 2 through 6 | 2 | 4 | 7 | 0 |
| 9 | 2 through 13 | 9 | 11 | 14 | 0–7 |

Edges are relative to accepted START at 0. LOW
length 9 aligns the raw observation with the
8-clock guarded version, whose WAIT takes one
more edge. The original may finish early on no.
Here either decision has the same timing.

[SevenRouted](../../Pinwheel/Collective/SevenRouted.lean)
proves `Route.success` with the same
`Record.Net.Works` and fault histories as the
normal-return obstruction. Every honest device
is also COMPLETED, released, with one valid bit
in its own queue. `two_schedules` instantiates
the two deadlines. `settled` permits independent
honest path delays as in the table, still with a
common effective fault action at the contact.
It gives one decision that survives every later
clock with idle hosts. `lost` shows the first
larger delay sees a released voter even on yes.
There is no analog timing evidence here.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenSelector
```

Local `record-proof-34..37`, joint axiom checks
in `36` and `37`. Stop at the expression and
machine proofs. An external fixture computing
a new input would change the challenge. For a
demonstration on the actual chip, keep both the
deliberate timeout and the
[price of forwarding](collective-aperture.md#the-price-of-a-second-use)
visible.
