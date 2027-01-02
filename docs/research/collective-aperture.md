# How late can you hear your own vote?

Keep the [challenge](collective-showcase.md#the-demonstration-to-build)
and the two original voting wires. Use one resident
program and START count 1 for yes, 0 for no.
Test a stream with only output 0 driven low during
its single HIGH tick, followed by a standalone
wait for both low with released pins, then HALT.
A no skips the stream. Could the sampler pipeline
give a late listener the same observation as one
that began polling three clocks earlier?

Test these costs against the [resident echo](collective-echo.md)
and the [normal-return obstruction](collective-record.md).
Count clocks from acceptance, including the exact
raw pair each wait can see. Try one-clock changes
to the guard budget, HIGH duration and path delay.
Keep failure histories for both the bounded and
unbounded versions. Check whether avoiding FAULT
requires a participant that cannot return to service.
For comparison, take the pulse off the end of the
resident echo and try holding the wire low in idle.
Charge the use of the wiring after termination.

Use previous [comparison limits](collective-language.md#comparison-contract)
with fresh `record-proof-*` or `aperture-*`
attempts, one Lean thread, up to 10,000
mathematical histories with at most 256 clocks
each per short comparison, up to 1 million
chip edges per short replay on the original
public pins. Use the existing parallel runner
and verified model inputs from the [prior replay](collective-showcase.md).
Treat models, RTL, zero-delay gates and
physical timing separately. Keep the entry fixed.

## When a delay helps

The first trial `aperture-rtl-01` checks
139,517 chip edges in 13 votes including
a five-vote series on one upload. With the
shortest pulse, 4 polls work. Losing one
poll, gaining one HIGH clock, or delaying
the good sources by one tick can split
honest decisions. Even waiting forever
does not cure the extra HIGH tick.

Try a more precise contract. Let each honest
**sender** have a fixed transport lag in
[D,E], the same for every receiver. Allow
different senders to have different lags.
Keep the fault's delivered waveform common
and otherwise arbitrary. Try pulse width H
and start s. The no voters listen starting
at raw 1, the yes voters at s+H−1. Test the
following proposed necessary and sufficient
conditions with finite budgets B.

* D ≥ H−1. The earliest pulse starts no
  earlier than the late listeners.
* E−D < H. The pulses cannot miss one
  another when all honest voters say yes.
* B ≥ s+H−1+E. The early listeners stay
  long enough for the latest pulse.

At H = 2 and s = 4 this predicts [1,2] and
B = 7 can work where [0,1] fails. Compare
an extra tick at just one receiver. Separate
a theorem about observation intervals from
a proof about `Ready.step`. For the finite
sweep use at most 50,000 input combinations
with at most 32 raw times each, including
trials built deliberately to fail.

The [finite comparison](../../test/test_collective_aperture.py)
covered 11550 histories. Use one clean yes
source and a fault in the opposite bank, then
all yes with opposite extreme delays. The
initial name `aperture-source-01` was already
taken by an older study. Creation stopped
before the test. `aperture-vote-test-01`
mistook a packed request for a record of
source fields. `02` rebuilt the START requests
and passed. In `aperture-rtl-02` all 22 votes
matched the predictions, including the splits
and unanimous failure outside the contract.
235,970 RTL chip edges. Replay with

```sh
python3.12 -B scripts/check-seven.py --aperture --tag fresh-pulse
```

Compare the common topology with guard-03 using
the same optional arguments as the [echo](collective-echo.md).
Keep the six other tap configurations in RTL.

[The interval theorem](../../Pinwheel/Collective/SevenExtremes.lean)
confirms all three inequalities exactly. Encode
H−1 as `extra` and use 0 for an unbounded
budget, dropping just the last inequality.
In the abstract model s can be any integer
starting at 2. On the program below s is at
least 4. Two tests suffice to reconstruct
this entire timing rule.

* Let device 1 be the only honest yes. Let
  device 4 help for just one raw clock during
  its pulse. Agreement requires both kinds of
  listener to include that tick or both to miss
  it. This holds in the whole range of possible
  pulses.
* With all honest votes yes, put A at the
  earliest delay and B at the latest, with a
  silent fault. There must be an overlap seen
  by the late listener, hence by both. Walking
  back to the earliest pulse start, the early
  listener is already listening. Walking past
  its final poll, the late listener would still
  be listening. Therefore the entire pulse
  range must fit inside both windows.

Conversely, any low on both banks needs an
honest pulse. Inside the limits, everyone
will see that pair. Unanimous yes has a
common tick at s+E. This covers **all**
clock-by-clock adversarial actions in this
[interval model](../../Pinwheel/Collective/SevenAperture.lean).
A width exists for an ample budget exactly
when **E ≤ 2D**. The shortest width is E−D+1
and its minimum finite budget is s+2E−D.
That is a direct synthesis rule, with the
chip's field bounds still to check.
Local `record-proof-26..27`, `27/joint.log`.
This is a different assumption from the
per-tap delay bound of the held ballot.

## The actual shortest program

```python
from streaming_ready_compile import Cell, Guard, Instruction, Pins, WaitLimit, lower

pulse = Instruction("stream", Cell(high_enabled=1))
test = Guard(3, 0, WaitLimit.misses(4))
listen = Instruction("drive_wait", guard=test, pins=Pins())
image = lower([pulse, listen, Instruction("halt")])
count = int(proposal)  # use in START
```

One image for everybody, no queue bits. The
words are `0000000010000001`, `010c000000000004`,
`0000000000000002`. Quiet host after START.
No other device or logic between a bank and
its receivers. At LOW length L and HIGH length H
the pulse starts at s = L+3. Here L = H = 1.

| Pre-edge clock from accepted START | Count 0 | Count 1 |
| ---: | --- | --- |
| 2 | Fetch WAIT | Boundary |
| 3 | Test raw 1 | LOW |
| 4 | Test raw 2 | Sink in HIGH |
| 5 | Test raw 3 | Release and fetch WAIT |
| 6 | **Test raw 4** last | **Test raw 4** first |
| 7 on miss | FAULT | Test raw 5 |
| 8 on hit | COMPLETED | COMPLETED |
| 10 on miss | FAULT | FAULT |

Every other clock has only the fault as a
possible source, on at most one bank.
`WaitLimit.unbounded()` instead gives the word
`000c000000000004`. On no, **all honest chips
stay BUSY**, phase WAIT, pins released. This
answer is stable under every later admissible
waveform. The chip cannot accept RELEASE in that
state. Reset would discard the decision.
On yes it still reaches COMPLETED. A stable
answer is cheaper than a reusable slot here.

[The reference states](../../Pinwheel/Collective/SevenFlash.lean)
are kernel checks on the Ready functions for
both word choices, both START counts, both
answers and nine retimed states. [The reduction](../../Pinwheel/Collective/SevenStick.lean)
proves any two input histories with the required
contact pattern have the same relevant effect,
and extends it through every later tick.
[The network](../../Pinwheel/Collective/SevenStagger.lean)
proves the pattern from the fault model itself.
`works` proves agreement and validity in the very
same model as [the lower bound](collective-record.md#the-obstruction-on-readystep).
`record` adds persistence on all extensions,
including the nonterminal no.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenStagger Pinwheel.Collective.SevenExtremes
```

Local `record-proof-28..30`, `30/joint.log`.
`aperture-vote-pins-01` at `ba0f94c4` reproduced
all 22 RTL votes and 11 common-wiring votes at
guard-03, 118,846 gate chip edges, in 322.627 s
total. Both common `batch/pins.hex` files have
SHA-256 `6c91d11800c6942b6e955f133b647b5e3779b9e08815c9189b74734dcb6f30c6`.
These include the failed agreements for three
polls and for a wider pulse. Changing just the
arrival at device 7 broke the protected interval
in an RTL control. A claim of physical tolerance
would require evidence of a common delivered
fault action and measured arrival constraints.

## Trade a word for a wire

Keep the echo's shared stream and HALT with
L = 8. Remove the pulse. Set `idle_enabled=1`
on COMMIT. From the terminal state each device
keeps sinking its bank, including between votes.
This can help the later voters finish after a
yes. Unfortunately it also advertises **yes after
no**. In `aperture-park-01`, four consecutive
RTL votes on seven devices and one passive
listener took 37,440 chip edges. Every active
honest voter recorded yes, no, no, yes. The
listener recorded four yeses. The full
`--echo` check with this extra case took
185,072 RTL edges. This is a dedicated-bus
experiment. It gives no electrical assurance
that permanent drive is appropriate.

### Which devices actually have to reply?

Keep each device's assignment fixed across
votes, independent of its proposal. Give
it the two-word stream and HALT with idle
released or idle low, or the three-word
echo with idle released. Require the common
first result as before. Then separately
require a later listener to recover it from
the second pair alone. Try to minimize
**installed words across the seven voters**
for each requirement. Compare the number of
commands with elapsed upload time. Keep all
other costs fixed. Test the assignments in
the two-contact model, then compare cases
on the public pins. Use the same edge limits
above. For the finite assignment comparison
use the [standard search budget](collective-language.md#comparison-contract)
per part and retain fresh `echo-cost-*`
receipts. Keep low-idle results apart from
the released program's claim.

The [finite check](../../test/test_collective_forward.py)
visits 2,187 assignments. Each gets 7 × 64 × 4
possible fault locations, honest proposal vectors
and pairs of fault actions. In three parts of
1,306,368 histories, compare the seven decisions
and ask if **any** decoder of the second pair
can recover the first answer. The first
`echo-cost-test-01` rejected my aggregate count
of 1,360. For n members in one bank, discard
all-release and the 2n ways to leave just one
helper. Hence (27−7)(81−9) = **1,440** valid
for voting. Only **44** assignments also
support the listener. `echo-cost-test-02`
and `echo-cost-existing-01` passed.

`aperture-roles-01` checks the new mixed
assignments on public pins. In four assignments
with the same wiring, compare the same ten
votes with guard-03 under a fresh `echo-cost-*`
tag. Include the passive listener in all
eight-device replays. Use up to 120,000 chip
edges per model and retain the negative controls.

### The price of a second use

Call a voter a helper if it pulses on success
or holds low in idle. At raw tick 9 each yes
sinks its bank. If the answer is yes, the no
voters have another cell at tick 20. They now
sink, along with the helpers. A no answer at
tick 9 instead leaves only the idle-low voters
driving at 20. Exempt the faulty driver from
each rule. It can act independently at both
contacts.

[Forward.local_iff](../../Pinwheel/Collective/SevenRoles.lean)
proves agreement exactly when each bank has **at
least two helpers**. If all its helpers can be
removed by one fault, choose one honest no in the
other bank and otherwise honest yeses. Both banks
have votes at tick 9. The fault withdraws, the
sole dissenter sees an empty bank at tick 20 and
returns no after the other devices decided yes.
With two helpers per bank, a first yes always
makes it through. A first no ends the vote for
everyone. Validity of the first answer follows
from [the split](../../Pinwheel/Collective/SevenSplit.lean).

`Forward.publish` excludes **every** idle-low
voter if the later answer has to be recoverable.
Put the fault on the other bank. After a unanimous
honest no it can help that idle voter make both
wires low. The same fault location can give the
same second pair after a yes. Even a listener
told that location cannot distinguish them.
With no idle drive the later listener just tests
the same predicate. The message is already in the
form of the next question.

[Forward.price and upper](../../Pinwheel/Collective/SevenForward.lean)
give exact costs **within these three roles**.
Lean covers the two-contact model. The guard,
timing and machine proofs for the uniform echo
are [separate](collective-echo.md). Here are
charges for seven voters at L = 8, with the
same four commands per port per subsequent vote.

| Installation | Words | WRITE + COMMIT | Cold clocks in parallel | Forward? |
|---|---:|---:|---:|---|
| Idle low everywhere | 14 | 21 | 736 | No |
| Pulse on 1, 2, 4, 5 | 18 | 25 | 981 | Yes |
| Same pulse program everywhere | 21 | 28 | 981 | Yes |

Fewer writes save aggregate service. The slowest
port still takes 981 clocks if **any** chip pulses.
The passive eighth listener adds two words, three
setup commands and another port. No TX or RX bits
are needed. The 986 clocks per active port include
the scheduled post-decision reads and RELEASE. No
read at tick 9 is needed to generate tick 20.
With idle released, only the 18-word and 21-word
rows above work. Of the 44 forwarding assignments,
18 attain the minimum.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenForward
python3.12 -B -m unittest discover -s test -p test_collective_forward.py
python3.12 -B scripts/check-seven.py --roles --tag FRESH
```

Local `record-proof-31..32`, `32/joint.log`.
`echo-cost-pins-01` at `97344ff0` with both optional
gate inputs passed in 301.454 s. In each model
the ten eight-device votes used **108,312** chip
edges. RTL and guard-03 `batch/pins.hex` SHA-256
`517918705f80a61ba0a7632164cf0727ecdbc29ce7661f093bd6835450d7b6c8`.
The `three` case with only 1, 2, 4 pulsing gives
`100-1110` (fault 4, listener last). Replacing
the pulse at 1 in the four-helper case by idle
low gives `000-0001` on an all-no vote with
fault 4 sinking only at tick 20. These histories
check the timing for those inputs on ideal
digital nets. They leave the general refinement
of mixed roles to the machine open.

### Close the gap to the machine

For L = 8 and **one installed vote from fresh
state**, the two contacts now follow from the
clocked machine.

1. [SevenBoard](../../Pinwheel/Collective/SevenBoard.lean)
   gives the three programs and the passive
   listener. For each proposal the kernel checks
   a reference run for each pair of answers.
   START carries the proposal, including when
   the installed program is shared.
2. [SevenTwo](../../Pinwheel/Collective/SevenTwo.lean)
   replaces the reference inputs by any history
   with the same two coincidence bits at 9 and
   20. The old second sampler stage affects
   control only at those polls. There is no
   receive data. All other state agrees after
   setting aside the two live sample stages.
   `Part.Seen.prediction` gives the output,
   busy interval and exact retained phase for
   every tick from 2 onwards.
3. [SevenRelay](../../Pinwheel/Collective/SevenRelay.lean)
   drives the two ideal wires with the actual
   output enables. At 9 the honest outputs use
   only proposals. At 20 they can also use the
   first answer. This ordering is the reason we
   can substitute the two-contact rule even with
   feedback. `arbitrary` allows every waveform
   of the one faulty output.
4. [SevenHandoff](../../Pinwheel/Collective/SevenHandoff.lean)
   lifts both directions. `consensus` shows
   mere agreement already forces the first
   answer in this family. `honest` gives
   unanimity. `vote_iff` and `handoff_iff`
   characterize when the installed programs
   work, including what the eighth records.
   `cost` counts the encoded rows for the
   seven actual program images. All decisions
   persist from tick 36 while hosts stay idle.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenHandoff
```

Local `record-proof-38..43`, `43/joint.log`.
The full proof starts at accepted START on the
installed program. It assumes synchrony and
identical instantaneous views of each bus.
The listener has no output on the buses.
The guard's intentional FAULT must
be an acceptable no. Independent host ports,
COMMIT, serial inspection, RELEASE and reuse
across votes belong to the digital comparison.

## Can we reuse a proof after RELEASE?

A first instruction that waits immediately
could see a different bus on the next launch.
Try one wire, idle low, one guarded wait and
HALT. Ask which images, with no host actions
during the computation, forget the START
sample by the third transition for **any**
raw history. Try to use that criterion as
a composition rule for instantaneous wiring.
Can we lift the vote, handoff and retention
results across RELEASE and a new ballot with
the same uploaded programs? Count generations
and transfers explicitly. Look for an actual
failure of the unrestricted rule. Work first
in Ready.step with one proof thread and the
existing local limits. Keep public serial
transactions and physical timing separate.

### A rule for restarting a circuit

Use an arbitrary set of equal-depth machines.
Each has its own fixed program and count for
this invocation. At every tick a function of
time and **all current output pins** supplies
each pair of raw inputs. Different chips may
see different bits. There is no propagation
memory. Hosts give a simultaneous accepted
START and then stay idle. Compare a free
installation with a fresh one using the same
function, programs and counts.

* Before tick 0 the outputs can differ. For
  each image compute one Boolean. If row zero
  is DRIVE_WAIT, test its guard on its raw
  inputs at START. Otherwise take false.
* The runs have identical pins from tick 1
  through tick 2 for free. From tick 3 onward
  they agree on **the whole machine state**
  up to generation and transfer tags **iff**
  the two sets of Booleans agree chip by chip.
  This includes the live samplers and queues.
  Necessity concerns this strong guarantee.
  A later observation might hide a difference.
* Why just one bit? START clears execution
  state. The first FETCH cannot inspect the
  old sampler contents. A wait can act at
  tick 2 on the START sample. A hit goes
  to FETCH and a miss cannot. No other
  instruction captures or tests data that
  early. From there, equal pins and a common
  wiring function give the same next inputs.

[SevenRestart](../../Pinwheel/Collective/SevenRestart.lean)
proves the transfer rule for fixed inputs.
[SevenLaunch](../../Pinwheel/Collective/SevenLaunch.lean)
identifies exactly which samples are forgotten.
[SevenFeedback](../../Pinwheel/Collective/SevenFeedback.lean)
closes it under wiring in `Circuit.restart`.
A convenient sufficient condition is that
the first word is a stream, even if guarded.

After [RELEASE](../../Pinwheel/Collective/SevenReuse.lean)
each output is the program's idle value.
[SevenRepeat](../../Pinwheel/Collective/SevenRepeat.lean)
gives a stronger rule for **two** such launches.
`Circuit.repeatable` gives the same state from
tick 2 up to tags, even for an immediate wait.
The old sampler contents and an arbitrary gap
no longer matter. This limits memory through
a completed RELEASE. Under these assumptions
a program can tell a cold launch from a later
one, but cannot keep counting launches. The
host can see the tags. Another START is refused
at transfer 65535. No claim here covers a
delayed line, persistent external state or a
participant still running across launches.

### One loop of wire

The assembler requires one stream and a final
HALT or FAULT. A bare wait then HALT was
rejected. Keep that rule and try this instead.

```python
from streaming_ready_compile import Cell, Guard, Instruction, Pins, WaitLimit, lower

wait = Instruction("drive_wait", pins=Pins(), guard=Guard(1, 0, WaitLimit.misses(1)))
skip = Instruction("stream", Cell())
image = lower([wait, skip, Instruction("halt")], idle_enabled=1)
```

Connect output 0 back to input 0 with a
pull-up. Hold the other input high. START
count zero. The stream takes just one fetch.
When the wait comes first, the wire is still
high at the first START. The chip pulls it
low in idle after the first timeout and keeps
it low through RELEASE. At the second START
the same image sees low. Swap the two words
and the wait tests tick 1. Both runs see low.

[SevenOnce](../../Pinwheel/Collective/SevenOnce.lean)
checks both programs through RELEASE and the
next decision. `insensitive` checks the swap
from *any* admissible free state in the model.
The words in hex are `0044000000000004`,
`1` and `2`. Lean checks in local
`record-proof-47..52` with axioms in
`51/joint.log` and `52/joint.log`.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenOnce Pinwheel.Collective.SevenRepeat
```

For a public comparison run three launches on
one upload, with no reset. Try both orders
with idle released and idle low. Check every
enable, sample, BUSY edge and accepted
inspection. Use RTL and the same guard-03
functional gates for instantaneous wiring.
In RTL also try one tick of propagation after
the swap. Allow at most 25,000 chip edges per
model and ten minutes per simulation. Keep
all attempts under the existing limits.

The [one-chip replay](../../scripts/collective/once.py)
uses three STARTs. Each takes 986 clocks with
the two inspections and RELEASE. Boot takes
981 clocks including reset. Four setup commands,
twelve runtime commands, one output, one input
plus a second high input and no payload bits.
The tag increments on each accepted START.
Read each entry below as the retained decision
and its tick from START. F means FAULT and
C means COMPLETED.

| Row zero | Idle | Wire lag | First | Second | Third |
|---|---|---:|---|---|---|
| Wait | low | 0 | F3 | C5 | C5 |
| Skip | low | 0 | C5 | C5 | C5 |
| Wait | release | 0 | F3 | F3 | F3 |
| Skip | release | 0 | F4 | F4 | F4 |
| Skip | low | 1 | F4 | C5 | C5 |

The delayed input revives the counterexample
after the swap. Its tick 1 still carries the
initial high on a cold launch. This last row
is RTL only. The other rows agree with the
guard-03 logical netlist on all 15,756 edges,
including boot. This is digital evidence.
There is no measured timing margin for this
loop on a physical assembly.

```sh
python3.12 -B scripts/check-seven.py --restart --tag FRESH
```

Add the [gate inputs](collective-showcase.md#direct-digital-check)
for the netlist comparison. Local
`restart-rtl-01` indexed the empty schedule
before the first START. Set that frame at
zero. `restart-rtl-02` and `restart-pins-01`
agree on all five runs including the control,
19,695 chip edges. The second also checked
the exact START frame, and took 19.767 s.
Both instantaneous pin files have SHA-256
`03b6e836ec57203065956102d6f6b17dbc0d83c5dfc0dc2df74837aeff9318c2`.

### Two votes on one installation

[SevenReplay](../../Pinwheel/Collective/SevenReplay.lean)
instantiates the circuit rule. All eight programs
start with a stream, even the listener. The two
launches can disagree on the physical inputs at
tick zero without changing any poll. The program
is independent of the proposal. Only the START
count changes. The faulty slot drives the wire
with its arbitrary waveform. Its internal engine
is a bookkeeping copy. Its responses are never
needed for an honest decision.

[SevenDrain](../../Pinwheel/Collective/SevenDrain.lean)
checks the queues and shift counts are empty by
tick 36 and stay empty until RELEASE. This also
covers the deliberate timeout. A release with
the right generation and transfer works, and an
arbitrary idle gap is allowed. There must be room
for the second transfer. Generation is unchanged.

[SevenPair](../../Pinwheel/Collective/SevenPair.lean)
uses this in the edit checker. `Consecutive`
compares the two contact pairs and all honest
busy and retained phases, from tick 1 onward,
including the listener. Both ballots use one
installation. At the core boundary, quantify
over each off-contact waveform, the initial free
states, inspection time from tick 36 onwards and
the idle inputs between ballots. This establishes
the result after decoding host actions. Framing,
correct delivery of those actions, valid images
at launch and the mapping to the pins remain
separate obligations.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.SevenPair
```

Local `record-proof-53..55`, with joint axiom
checks in `55`. [Run an edit](collective-showcase.md#try-the-edit-offline)
to instantiate the theorem.
