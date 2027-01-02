# Can the host go quiet during the whole repair?

## The comparison

Start at `da8deccd`. Keep the [editable
program](collective-return.md#editing-a-program-without-losing-the-theorem)
and its independent greedy meaning. The 63-chip
implementation lets each participant load
new bits during the run. Fix the conflict graphs
as on the page and give each of the 12 requesters
only one private START operand. The three seven-bit
columns of the roster and the four-bit question
can be installed independently **before** launch.
No installer sees an intermediate address.
Compare changes of input, program and host service
honestly, including cold boot from scratch,
whether changes require reloading, total port
clocks, number of clocks, actual connected nets
and latency. Keep the general Flow installation
as a control. Same unmodified silicon in all
experiments.

Use the existing [short comparison limits](collective-showcase.md#short-path-to-test),
one workload at a time and one concurrent proof
thread. Use fresh `quiet-*` names for the local
evidence. Allow up to 1 million chip edges per
pilot. Before a longer independent replay record
the cases, time and resource limits here. Check
the two edits, the answer-preserving roster edit,
full coverage, a changed question and deliberate
timing faults. Check the request space separately
from individual wire and timing obligations.
No global optimality claim or physical testing.

## A candidate layout

1. Allow a successful grant only at a particular
   time. A second START credit delays a request
   past its slot. A conflict delays the first
   credit. Either way the transmitter can still
   complete normally. Can all late votes be kept
   out of every future aperture? B inhibits the
   next job on a private bus. A needs only jobs
   2 and 4 to inhibit another one. Copy 2 a slot
   later with an extra pulse row. Merge all 12
   grants on a single pulled-up wire.
2. Have a single guard wait for the grant line
   to be free at a short strobe. Change the
   **first** such reply into a pulse that selects
   one time in each of three independently stored
   columns. Include an all-served sentinel.
3. Match a column bit with the pulse. Delay
   each response in proportion to crew number.
   The fastest response should win, including
   an unconditional fourth, fallback response.
   Can a late common pulse complete **all**
   the losing chips without affecting the answer?
4. Give the RX chip only this race wire and
   a periodic table. Use the first low to sample
   the other input. If jobs are 36 clocks apart
   and crews nine clocks apart then the same
   four-bit question works in every job. Try
   every question with one periodic stream,
   including 0101, 1010 and a run across the end.

Aim for continuous independent zero-to-two
clock tap delays. The seven dates and eight-bit
guard limits make the far boundary interesting.
Keep synchronous launch, pre-edge snapshots and
stable open-drain resolution explicit. Require
a real queued RX bit, all devices released and
no unexpected timeout. Preserve failed attempts
and examine whether the interface assumptions
change when any component is reused.

## Pilot and a simpler candidate

`quiet-pilot-01` passed a relative path twice
to the Verilog compiler. Keep its compile log.
With an absolute output path, `quiet-pilot-02`
ran five connected RTL trials using delay two
everywhere. All 22 chips accepted their commands
and released. For the usual two edits the queued
bits were 1 and 0. The raw samples were at 389
and 470. The sentinel, the all-yes question and
the all-no question returned 1, 1, 0. This is
a pilot. Keep its Verilog, pin files and log
until the comparisons have been independently
replayed.

That program used one credit for a request and
two for no request. A second credit means a
second guard, with a possible further conflict.
The bit counts 1 and 2 also change two literal
bits. Try instead the actual **zero count**.
It skips the stream, leaving the rest of the
program intact. With six LOW clocks this should
place the unused pulse nine ticks early. A
granted request would be exactly on time,
a rejected one at least five clocks late.
Test whether getting rid of the second contact
simplifies the proof and changes exactly one
START bit. Keep both the vote pulse and the
delayed copy away from the other slots.
Same comparisons and limits.

### The zero-credit trial

`quiet-pilot-03` reproduced the five answers.
`quiet-pilot-04` reconstructed their pre-edge
inputs, drive enables, levels, BUSY and queued
RX results with [intervals computed from the
words](../../scripts/collective/quiet_pins.py).
Model a sink as a set of ticks. Compute provisional
drives assuming any later port is silent. Resolve
every input again with the **complete** drives
and require exact closure. All 4,032 question
positions and displacements matched in
`quiet-table-01`. One unguarded periodic
stream with one aperture per period suffices
for each of the sixteen cyclic patterns.

This trial has 94 uploaded words, six maximum,
3,073 ticks through RELEASE, 39,696 active
port ticks. Keep it. Can we save one word on
each of the three longest images by sending
a **veto** on no and releasing on yes? Then
HALT would automatically prepare the final
clean-up test. Check the last possible low
tick from the preceding row against the
earliest clean-up pulse. Try tightening the
closing deadline after checking the latest
output. Same bounded comparisons.

## Verification decision

`quiet-pilot-05` passed the same connected RTL
trials with release-as-eligible columns and
closing service scheduled from tick 580.
`quiet-finite-01` exercised 128 mixed edits.
`quiet-perturb-01..02` searched for individual
late taps. On the two regular edits, changing
**only** a single tap from two to three clocks
changed the final answer in just one of the
checked cases, B job 1 to B job 2 on the
first example. Preserve this control. Try
separate failures at the other joins, including
a lost final wake-up with a correct final bit.

Use the existing network runner and timing
limits. Compare 12 selected 22-port trials
through the simultaneous Lean model and
partitioned RTL and guard-03. Charge 61,424
chip edges per trial and model, 737,088 in
each full pass. At most four simulator processes,
one Lean thread in the runner. Allow up to
60 minutes per full replay, under 3 GiB of
local output for the comparison. Use an initial
source-only check on the same cases. Independently
drive these trials through live connected RTL,
within the pilot bound. Require the same
interleaved record identities. Test the complete
4,096 request space in four partitions with
reproducible varying rosters, masks and taps.
Compare the per-row gate and question behavior
separately. Prove the timing claims under the
concrete sampling and wiring assumptions. Keep
all four kinds of evidence separate.

### What changed when the wait became bounded

The [twelve trials](../../scripts/collective/quiet_trials.py)
used 91 words, at most five per chip. All
used 22 parallel host ports, 10 pulled-up data
nets, a common clock and synchronized starts.
The cold 2,792 ticks include 1,471 for upload
and 1,321 from the first START bit through
release. Of 159 requests, 113 install or
commit, 22 start the run and 24 export,
acknowledge or release. The total is 38,961
active port clocks. No TX queue, one RX bit.
The [tests](../../test/test_collective_quiet.py)
check the budgets, columns and question
apertures. `quiet-tests-01` passed six tests.

`quiet-live-01` drove every port in one
connected RTL simulation per wiring, seven
compilations. `quiet-source-01` failed at
the first program re-encoding with “Different
encoded words”. The research replay driver
previously accepted only unlimited waits. Read
the eight budget bits at offset 54. Zero still
means wait forever, a positive value gives the
predecessor in `Fin 255`. Require exact equality
after compilation as before. `quiet-decode-01`
typechecked the [driver](../../scripts/CollectiveBank.lean).
`quiet-source-02` passed with exactly the
same 737,088 public chip edges as connected RTL,
trace identity
`7be1f20ab630def9379793ab45a528c7ae4cf813fa3ec04fb39bb6da6a9b6c1d`.
Reproduce with
`python3.12 -B scripts/check-collective.py --source-only --suite quiet_repair --tag FRESH`.
This is execution of the Lean model. It includes
uploads checked by recompilation and all public
pin records, including the responses to RELEASE.

The exploratory `quiet-perturb-03` reached
a lost strobe with *no* vacancy. Its one-answer
reporter could not unpack a missing hit. The
earlier `quiet-perturb-01` log and
`test_missing_strobe` keep the actual model
outcome, faults at 13 and 21 and no RX. This
case is outside the twelve-trial comparison,
which requires a returned bit. For the other
timeout, port 19 in `late-release`, the host
immediately releases without a status read.
The model predicts the fault from the missing
pulse and the premature BUSY fall. The RELEASE
response has already cleared it. Do not infer
an explicit fault report in that transcript.

### Independent checks

At `57dedb85` the 12 trials also passed
`quiet-pins-01` in 394 s. Use the same
command without `--source-only`, with
`--netlist FILE --models DIR` for verified
guard-03 and IHP functional models. The two
result digests are both
`e60056e5febf498677f2bd40d21df69a025c053b781ec03450d6908a894555ef`.
The interleaved trace identity is the same
as `quiet-live-01` and `quiet-source-02`.
Per-device RTL and gates receive a cut of the
simultaneous execution. The checker compares each
record, then resolves the wires again **from the
replayed outputs**. The live test provides a
separate check without those supplied samples.
Keep the local provenance, histories, compilations
and failure evidence under `build/collective/quiet-*`.
No propagation, metastability or electrical
qualification is implied by the functional models.

`PYTHONPATH=scripts python3.12 -B -m collective.quiet_trials`
took 21.5 s for `quiet-finite-02`. It exercised
all 4,096 input pairs and reached every one of
the 28 job/crew pairs. One seeded assignment
per input varies the roster, question and tap
delays. This is an interval calculation from
the words, with full wire closure. The
independent finite checks in the tests cover
all 128 columns and all 16 questions.

### What carries the two addresses

Use pre-edge times from the start of the
parallel START requests. The
[vote proof](../../Pinwheel/Collective/FlowQuietVote.lean)
allows each tap a separate fixed 0, 1 or 2
clocks. In provider A only 2 → 4 and 4 → 5
are conflicts. B uses 0 → 1 through 4 → 5.
A guard opens at 256 + 36j. A grant for j
drives seven ticks starting at 290 + 36j,
a skipped credit starts nine ticks earlier,
and a conflict delays that pulse by five to
seven ticks. Thus exactly the greedy grants
are low at the strobe 292 + 36j plus clock
tap delay. One pulse can both signal a grant
and inhibit a successor. A adds a delayed
copy of job 2. Self-taps and other dates on
the conflict bus are harmless during the
eight tests. The proof uses at most one
predecessor *per date*. Try merging two. A
winning pulse delayed by two and a late losing
pulse can keep all eight tests low even on
legal taps (`overlap`).

[First match](../../Pinwheel/Collective/FlowQuietSelect.lean)
combines that strobe with the absence of a
grant. Job 6 is the sentinel. The match V
by tick 510 sends four ticks starting V+5.
Three responders test this request in
conjunction with their private, released-for-yes
columns. The final return to LOW after each
pair of rows repeats an old veto. It misses
every query window. HALT releases even that
last veto by 547. The unconditional final
wake-up starts at 549. With two clocks'
delay this is exactly the 255th poll from 297.

[Race](../../Pinwheel/Collective/FlowQuietRace.lean)
adds 5 + 9i to the contact time at crew i.
The first low at the reader arrives at

```
R = 302 + 36j + 9i + error
j = (R - 302) / 36         integer division
i = ((R - 302) / 9) mod 4
```

The error is 0 through 6. The fallback
response V+37 arrives by tick 549 even at
the sentinel. A responder awakened by the
clean-up starts no earlier than 554. Both
intermediate addresses are recoverable from
one time, even though RX stores only one
bit. `quiet-proof-01..03` built these modules
and checked the listed results for standard
axioms. These are theorems about the explicit
pulse schedules and guards. The next checks
are whether the question stream implements
every mask there and which schedules the
actual Ready programs emit.

### Does another address fit?

Hold the question-independent, ordered reply
times and independent taps fixed. Let a
periodic question waveform be arbitrary.
Use one guard and place the forced wake-up
seven row periods after arming it. Compare
this whole class, then specialize to one
repeated question cell. Keep the pure timing
model separate from synthesis and from
observed device behavior. Try the alternating
question even when the cell period need not
divide the row period. Use the same local
proof limits. No broader claim about all
compositions or chips.

[Capacity](../../Pinwheel/Collective/FlowQuietCapacity.lean)
gives an exact price. For h positive ordinary
crews, one fallback and maximum independent
tap delay d, **all** Boolean questions fit
some such ordered periodic layout of row
length P iff

```
P ≥ h (4d+1) + (3d+1).
```

Indeed every tick in the uncertainty interval
is attainable. The three forward delays,
minus one delay on the table, give −d to 3d.
The fallback loses one forward delay. If two
intervals share even one tick, a question
accepting just the first address asks that tick
to have two different values. This includes
the wrap to the next row. Conversely, paint
each disjoint interval with the associated
bit. For this bound the waveform has no
instruction budget.

Require 7P+d < 255 for the delayed wake-up.
Then at d=2 at most three ordinary crews fit.
With all three we get 34 ≤ P ≤ 36. Uniform
spacing forces 36 and 9. With three crews
d=3 cannot work even with unequal spacing.
`quiet-proof-04` checked these results with
standard axioms only.

There is less freedom on the real question
interface. Ask just mask 1010 at the same
four positions for all seven rows. Let the
question be a steady train with integer
period q and at most one rising edge per
period. The bounds in
[Train](../../Pinwheel/Collective/FlowQuietTrain.lean)
give **P=36, q=18 and the first three positions
0, 9, 18**. The last can lie from 27 through
29 by this argument. We use 27.

Here is the counting argument. The first two
answers require nine consecutive samples
apiece of opposite value. Those residues
must be disjoint, so q ≥ 18. There must be
two rises in each row, at least q apart
globally. From the end of the first nine
zeros through the beginning of the last
seven ones there is room for at most 7P−16
ticks between the first and last rises.
Hence 13q ≤ 7P−16. But P ≤ 36. The only
possible pair is (36,18). Another zero
at 18 forces the first run of ones to
start by 9, and another one at 27 forces
the next run of zeros to start by 18.
`Capacity.geometry` in `quiet-proof-05`
uses the independent tap model even for
mask 1010 alone. It never assumes q divides P.

This prices a particular interface. The table
knows the question, independently of which
job or crew is chosen. Each job is reachable
([witnesses](../../Pinwheel/Collective/FlowReturnReach.lean)),
and a one-hot or empty roster row can select
any of the four responders. The lines are
preprogrammed, every query is answered by
one sample, and the steady portion of the
train spans the answer windows. Triggering
the table from the job wire, precombining it
with the roster, calibrating delays, using
different numbers of propagation stages, or
moving the final wake-up changes the problem.
The lower bound is specific to this interface.
Physical margins remain unmeasured.

[Pattern.response](../../Pinwheel/Collective/FlowQuietQuestion.lean)
meets the bound. Start with the four positions
that should sample low. A circular run of zeros
is one HIGH phase driving a sink. Rotate the
pulse to the start of the run, and halve the
period for masks invariant under a shift by
two positions. Include the empty and full
runs. The proof checks the 16 shapes with
`decide +kernel` and the timing for arbitrary
job, roster, requests and independent delays
by interval arithmetic. For the alternating
question the emitted signal on all 252 table
ticks is exactly
[an 18-tick square wave](../../Pinwheel/Collective/FlowQuietAlternate.lean)
satisfying `Train` and `aligned`.
`quiet-proof-06..07` built the two modules.
All listed theorems use only standard axioms.

Next, connect this interval account to the
Ready execution rules. Keep the chip code
unchanged. Work from the documented moment
of START acceptance in a runtime execution,
using the current command, sampler and FIFO
semantics. Prove the link in reusable parts,
including the no-service assumption. For the
small images check encoded words against the
Python installer. No claim that Lean has
verified the Python compiler or placed silicon.
Same proof and finite limits.

### Execution rules

The reusable [phase rules](../../Pinwheel/Collective/FlowQuietCell.lean)
and [repeat theorem](../../Pinwheel/Collective/FlowQuietRepeat.lean)
start in `Pipeline.Execution`, with runtime
inputs and the actual `StreamingReady.step`.
[Series.point](../../Pinwheel/Collective/FlowQuietTrainRun.lean)
gives the pin at any tick within an unguarded
train. Count zero skips the stream in one tick.
For a [bounded guard](../../Pinwheel/Collective/FlowQuietGuard.lean)
the first matching pre-edge raw sample at u
is used at u+2. [Scheduled.next](../../Pinwheel/Collective/FlowQuietAwait.lean)
places the following fetch at u+4 plus the
extra HIGH time. The [reader](../../Pinwheel/Collective/FlowQuietReceive.lean)
uses input 0 for that guard. It queues input
1 from time u at u+3, reaches COMPLETED at
u+5 and retains the bit through any interval
with command zero and no RX pop. These lemmas
assume a successful launch. `Launch` takes
idle pins through time 90, acceptance at 90
and no subsequent restart. It suffices to
continue with idle inputs after the experiment.
`quiet-proof-08..13` built the modules.
These local facts do not by themselves prove
that the 22 executions are connected.

The role proofs at `quiet-proof-14..19`
instantiate the local rules. [Sends](../../Pinwheel/Collective/FlowQuietPads.lean)
checks levels and all three enables for every
tick and requires successful HALT before
service resumes. See the
[three consumers](../../Pinwheel/Collective/FlowQuietActors.lean),
[strobe and wake-up](../../Pinwheel/Collective/FlowQuietStrobe.lean),
[seven-bit columns](../../Pinwheel/Collective/FlowQuietRoster.lean)
and [question source](../../Pinwheel/Collective/FlowQuietDuty.lean).

One small mismatch is instructive. The abstract
table waveform repeats for exactly the needed
cycles. For mask 0000 the steady state is a
sink throughout. The chip returns to LOW for
one more tick before HALT. Thus it also sinks
at 552. The physical pin specification
`Machine.driven` includes this tick. The
reader has hit by 549, and the weaker guard
bound alone is enough to exclude 552.
`Machine.sample` proves that the extra tick
does not change any answer.

Each requester uses one of
[three copies](../../Pinwheel/Collective/FlowQuietBid.lean).
Send the pulse to the grant bus alone, to both buses,
or to the grant bus now and the conflict bus one
slot later. The extra row for A2 covers the edge
to A4. A4 and B0 through B4 use both enables
together. The [requester theorem](../../Pinwheel/Collective/FlowQuietJob.lean)
covers both START counts, including release after
a blocked sample. `quiet-proof-20..21` checked the
modules and the joint import.

Connect the outputs back to the inputs next. The
test is whether the simultaneous equations admit
a unique runtime execution with a retained decision,
for every permitted setting of the individual taps.
Compare the encoded per-role images and START counts
to the installer, retaining the preceding limits.

[Install](../../Pinwheel/Collective/FlowQuietInstall.lean)
constructs 22 valid images with a total of 91
words and at most five per role. Each role
has at most 15 START credits. [Links](../../Pinwheel/Collective/FlowQuietLinks.lean)
counts ten nets on 30 driving pads with 56
individual source-to-receiver delays.
[Plan](../../Pinwheel/Collective/FlowQuietPlan.lean)
predicts the output enables from the choices.
[Feedback](../../Pinwheel/Collective/FlowQuietFeedback.lean)
checks every required guard input on that
wiring. [Match](../../Pinwheel/Collective/FlowQuietMatch.lean)
proves the local outputs and reader record
given those inputs. `quiet-proof-22..26`
include an audit at this cut.

Next connect this to the existing [bank sampler](../../Pinwheel/Collective/Bank.lean)
and discharge the remaining execution premises
at the runtime boundary. Keep a separate
account of what follows for serial host frames.

### A closed runtime proof

[Machine.solve](../../Pinwheel/Collective/FlowQuietClosed.lean)
takes just a desk and the tap lags. The desk
holds two request masks, roster rows and a
four-bit question. Each delay is any fixed
integer in 0..2. Begin with free generation-one
machines and installed programs. Idle up to
simultaneous START on edge 90. Issue no other
commands. For **every** such choice there is a
unique network execution. All 22 are completed
with pins released by state 580. The reader
queues the correct one-bit chunk by state 552
and keeps it until service.

The step equation only uses installed images,
the START schedule, earlier chip states and the
[bank sampler](../../Pinwheel/Collective/FlowQuietSample.lean).
In particular no oracle supplies a raw input,
grant, job or crew. A zero-delay path consults
the state before the edge. To prove existence,
run the chips separately with the predicted
signals, prove that their outputs reproduce
those signals at every tick, then close the
wiring. Strong induction gives uniqueness.
[Run](../../Pinwheel/Collective/FlowQuietRun.lean)
handles the actual `StreamingReady.step` boundary,
including admission, both sampler stages via
the local rules and retention. The reader
needs no service to reach its result.

[Result.contacts and Result.interpret](../../Pinwheel/Collective/FlowQuietTrace.lean)
identify both first matches on the actual raw
pins and connect the answer to the *same*
`Least` and `Return.ask` as the general program.
A seven-row roster gives job j and crew k.
The first low on RX input 0 from tick 302
occurs at t ≤ 549. The pair is
`((t−302)/36, ((t−302)/9)%4)` with integer
division. The simultaneous level on input 1
is the answer. The reported time is observable
to a trace probe. Only the bit enters the queue.

`RunToService.export` needs the runtime
contract only through edge 579. Later
service can proceed. `quiet-proof-27..30`
include audits of these theorems using only
standard axioms. The proof does not establish
how the serial host realizes the contract,
boot, RTL equivalence or physical timing.

### Checking the installer

From the checkout run

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.FlowQuietTrace
PYTHONPATH=scripts LEAN_NUM_THREADS=1 python3 -B -m collective.quiet_images
```

[Lean](../../scripts/QuietImages.lean) computes 128
complete installations from the definitions in
the proof. [Python](../../scripts/collective/quiet_images.py)
rebuilds from the same inputs. `quiet-images-01`
checks every program word, idle pins, START
operand, tap, address, first vacancy time, sample
time and answer. Each provider takes every
six-bit input. Each column independently ranges
over all 128 bit strings. The question ranges
over all sixteen masks. These are projections,
not the full Cartesian product. In
`quiet-images-02` flipping the START count,
a program bit, a tap delay, the vacancy time or
the answer separately failed the comparison
and the originals passed. This executable check
can catch disagreement between the installers.
Only Lean's definitions underlie the theorem.

## One program, three layouts

Use the existing Flow handoff and query as
source. Decode the *syntax* only when the
whole source matches the six-job program,
including the register and windows. Compare
the fixed-program [63-chip installer](collective-return.md),
the 48-chip case with a jointly supplied
directory and policy, and the 22-chip case
with separately installed columns and policy.
The small installer may never evaluate either
intermediate address. Require the exact same
network as before on every request pair, and
reject changes outside the admitted fragment.
Keep the public replays and a change to a single
tap on the short path. For the browser use the
same clock and display checks as in the
[showcase](collective-showcase.md). Compare all
displayed levels against public pins for
representative runs. Use the same short limits,
up to 128 exported programs checked separately.
Keep faults as well as successes. The interval
and browser models are separate from RTL.

One question to revisit after the short path.
Does the extra tick on B1 to B2 have a simpler
meaning than an error on a single example?
A seven-tick grant starts two ticks before its
sampling slot. Three ticks of delay could make
an entire dependency disappear.

[flow_layout.install](../../scripts/collective/flow_layout.py)
takes one source and three layout choices.
`quiet-layout-01..02` compare all the fields
of the old installations, reject altered
source and disable the schedule, choices,
report and specialization functions during
quiet compilation. For each request pair
`quiet-layout-03` uses a seeded arbitrary
question and directory. It checks all 4,096
networks for equality with the earlier
installer and both addresses against the
Flow evaluator. `quiet-layout-04` checked
[generated Lean examples](../../scripts/collective/quiet_images.py)
for default, mixed taps and late blocker,
including literal images and START operands.
Only the first two apply the closed theorem.

At `adcdc873`, with the layout tests pending,
`quiet-erase-01` compared all 4,096 inputs with
the fixed example roster and question to the
same greedy jobs with just B1 → B2 omitted.
Only the tap from port 7 output 1 to port 8
input 0 takes three clocks, the rest take two.
No timeout. **All** computed grant masks and
both addresses and answers agree with the
modified graph. Of these 4,096 runs, 512 change
B's grants, 176 change the job, 144 change the
crew and 104 change the returned bit. This
is a finite interval check. Seek the general
explanation after integrating the example.

For the demonstration replay the first two
edits and that one late wire by default. Keep
the fixed-service routes as explicit choices.
Also offer the 12-case direct comparison under
the same one-million-edge limit and compare
its digest to `quiet-pins-01`. Check negative
outcomes even if the run stops normally.
A host can still be shifting out its START
receipt after command acceptance. No new
command, data transfer or intermediate decision
is needed from the host to get to the answer.

[demo-programs.py](../../scripts/demo-programs.py)
now uses 22 chips by default in Act II.
`show-quiet-01` ran all three acts in 9.5 s
here. `02` ran the twelve quiet networks with
`--quiet-grid` in 18.2 s. Their 737,088 chip
edges have the earlier `7be1f2…` digest.
`03-1..5` exercised the extra tick, swapped
directory, 63 and 48 chip layouts and a new
sentinel row. `show-check-quiet-01..03` checked
all the emitted Lean files. `quiet-reject-01`
rejected five invalid option combinations
before simulation. For a single edit use

```sh
python3.12 -B scripts/demo-programs.py --repair 110001 111110 0010 --quiet
```

Append `--late-blocker` for the fault, drop
`--quiet` for the general installer or replace
it with `--public` for the public table.
The directory printed by the command contains
`Check.lean`. For the current version first build
`Pinwheel.Collective.FlowQuietSlip` with Lake,
then check it with `lake env lean PATH/Check.lean`.
The [three-bit experiment](collective-dial.md#a-three-bit-experiment)
explains why this also covers the late blocker.
Changing layouts changes installation and wiring.
Inside the quiet layout, changing requests alone
affects only START counts and frame checksums.

### An offline instrument

[quiet.js](../programmability/quiet.js) generates
64-bit words, decodes them and clocks a small
interpreter of the Ready subset. It snapshots
all outputs before any step. The program
counter and internal states are model values.
The reference greedy choices are calculated
separately. `show-display-05` compared 18
connected quiet runs in `show-quiet-01..03` to
these [display checks](../../scripts/check-program-display.py).
All words, operands, taps, raw inputs, output
enables and BUSY values at all 581 snapshots per
chip and all displayed timing excerpts agreed.
This includes repeated runs, the four timing
failures and five extra custom commands across
the three layouts. `quiet-browser-01` checked all
request pairs twice in groups of 1,024, with and
without the slipped blocker. The JS model
reproduced the 512 grant changes and all programs
reached successful completion. The healthy choices
and decisions matched the independent greedy model.

The [workbench](../programmability/index.html#cooperate)
opens the 22 actual images. Pick a requester, move
from tick 328 to 330 and inspect how a pad sample
becomes a branch. The three-clock tap is arriving
in that interval. Switch to the crew race for the
consequence. The disassembly and internal cursor
come from the interpreter.

* `show-browser-06` checked two sizes. The label
  check in `07` missed a real label on the program
  selector. `08..09` passed with the corrected
  test at seven widths. 25 excerpts exported,
  20 distinct Python files. All exports identical
  between these last two runs.
* `quiet-export-01` checked 14 excerpts against
  [previously run files](collective-showcase.md#from-a-browser-edit-to-python).
  It ran all eleven changed exports, matching every
  trace digest against the CLI including
  `show-quiet-04` for a different sentinel.
  Its log lists the separate `bench-*` runs.
  `show-display-06` repeated the comparisons
  through `show-quiet-04`. Preserve these with
  the surrounding local attempts.

The [next check](collective-dial.md) tries to
turn the observed fault into a programming rule.
