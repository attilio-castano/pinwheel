# Read a result from a sensor clock

A transition from [one programmable
device](collective-showcase.md#can-a-clock-carry-a-result)
to a network. Connect the existing
[HX711 program](../../scripts/streaming_ready_hx711.py)
to its usual digital peer. Let another Pinwheel
hear **only the clock** on one input.

## First observations

The host asks for 24 data bits. The total
number of rising edges chooses the channel
and gain for the next read. Look more closely
at the **width** of the last pulse. In the
A128 program, a guard checks for high data
immediately after the 24th cell. At that point
the sampler still remembers the last bit.
A one is enough to end the wait early.

* `show-sensor-bit-01` used four values and
  all three programs. The last pulse for 0
  and −123456 was five ticks wide with A128.
  For 1 and −123455 it was three. Both other
  settings finished with three ticks in
  every case. 38,294 RTL edges in
  `bench-1798881251759425000`.
* `show-clock-01` used a relative bridge path
  that failed at compile time. Use an absolute
  attempt path. In `02` a three-word listener
  waited for the first rise and took one
  sample 243 ticks later. Its RX was 1 for
  −123456 and 0 for −123455, on the same
  command schedule. The sender read both
  values correctly.
* In `03` the listener took **three** samples
  244, 254 and 264 ticks from the first rise.
  The result identified one of four situations.
  A three-word variant took 24 more samples
  at the same period, with 24 leading ones.
  The original sensor program was unchanged.
  These are small RTL pilots with a one-tick
  clock-to-data response and a common clock.

## The test to keep

Each data clock is high for six ticks and low
for four. Use the first rise as a local origin.
The selection begins 240 ticks later. Number
the ticks of the selection from zero. High
intervals include the left endpoint only.

| Setting and last bit | High during selection | At 4, 14, 24 | At 4, 9, 14, 19 |
|---|---|---|---|
| A128 odd | [0,3) | 000 | 0000 |
| A128 even | [0,5) | 100 | 1000 |
| B32 either | [0,8), [12,15) | 110 | 1010 |
| A64 either | [0,8), [12,20), [24,27) | 111 | 1011 |

The four sets form a chain. Can fewer samples
suffice? Can we tolerate one tick of **extra**
delay on the suffix, relative to the first
rise? Try every arithmetic progression for
three samples, then four. Price the delay
word, the RX count and the return time.
Include a timing failure that looks exactly
like another valid word. Compare with reading
DOUT directly, observing only pulse count,
and asking a host to distribute a known mode.

Use the existing short local limits and the
two-port runner. Keep START, ACK and RELEASE
times identical across the two sensor values.
Inspect physical pad levels and enables,
the data bit, pulse count, both RX queues
and both deadlines. Test arbitrary lag only
in the mathematics. For direct comparisons
use up to 32 pairs of two-chip runs and
half a million combined chip edges per model,
up to ten minutes per attempt and at most
two Icarus workers at a time. Try guard-03
functional gates after RTL. Keep every failure
under a fresh `show-clock-*` name. Distinguish
the digital peer and the public pins of two
simulated chips from any physical measurement.

### Reading a clock on two copies

Use `python3.12 -B scripts/check-collective.py
--suite sensor_clock --tag FRESH` with the
[local tools](collective-protocols.md). The
[runner](../../scripts/collective/sensor_clock.py)
puts each copy in its own simulator, hooks up
the digital peer and samples PD_SCK before
advancing either machine. It compares the
entire clock and DOUT histories with the
predicted intervals, reconnects the listener
from the recorded sender outputs, checks its
bits at the predicted times against the later
framed reads, and checks both BUSY intervals.
Each A128 pair includes a digest comparison
of all host inputs from reset to RELEASE.

* `show-clock-04` stopped on case 26. At +2
  the expected second bit of the four-sample
  word was wrong for B32. Tick 9 now reads
  tick 7. The observation is 1110. The same
  reasoning gives 1111 for A64. Both are
  outside the nominal code. **Odd becomes
  even with a valid 1000**. For three reads
  +1 already turns A64 into a valid B32.
* `show-clock-05` checked 32 cases in 267 s,
  with the previous [guard-03 gate
  inputs](collective-showcase.md) supplied
  via `--netlist` and `--models`. All 64
  per-chip binary ledgers were byte equal
  between RTL and functional gates. Each
  model ran 236,608 chip edges. Suite digest
  `51142c9e29f4a32745709d75ee83a25f0e3701c9ba24a968df452b8b68474362`.
  This includes +1 with 32 ticks common lag
  from the first rise and an 840-tick ready
  time. Every original 24-bit read succeeded.

Each receiver starts with WAIT for the first
high. One all-disabled PULSE takes 240 clocks,
then STREAM samples at the chosen pitch.
End with HALT. Omitting PULSE with pitch 10
saves one word by capturing 24 leading ones.
Use a weak low before the first drive and
one extra input tap. PD_SCK has a single
push-pull source. The listener has no access
to DOUT.

With ready at 600 and zero common lag, rise
one is at 604. The four-sample listener
finishes at **869**, ten clocks before the
three-sample listener and two clocks before
the A64 sender. A128 uses four source
words, B32 five and A64 six. The four-word
listener brings the A128 pair to 18 commands
and 4,422 occupied port clocks, summing
both ports. Add one command and 245 port
clocks for each extra source word. Each
chip takes START, read, acknowledge and
RELEASE after its upload and commit.
Pad both boots to 1,716 clocks including
reset. Both operate on one clock. Each
host port is silent throughout [245,1240)
of the 1,981-clock active script. The host
reads both records later and interprets the
word. All receiver choices fit the same
padded interval.

A host that already chose the next setting
can use one sender and read the low bit of
its ordinary result. A direct DOUT tap can
also read the data with no width decoding,
but does not identify which selection was
sent from a pulse count. A counter on PD_SCK
knows the selection but misses even versus
odd. The point here is how much an observer
can recover on **one existing wire**, before
the original host drains RX. This effect
depends on the implementation and digital
return timing. It is not a proposed converter
specification or a measurement on hardware.

## What a clock can say

[Chain.capacity](../../Pinwheel/Collective/SensorChain.lean)
works for any nested sequence of subsets and
any list of fixed binary membership tests.
The Hamming weight of a reply increases by
at least one at each distinguished step.
So n queries buy at most n + 1 distinct
replies along a chain, although an unconstrained
binary word could encode 2ⁿ. Our example
achieves this bound.

Two adaptive chronological tests also fail
here. Query before tick 5 and three classes
are still high, with only one test to go.
Query any later and even and odd have already
become indistinguishable. `ordered` proves
this with an arbitrary choice of second
time depending on the first answer. In an
offline recording ask first about tick 6,
then about 4 or 17. `rewind` checks that this
works. A memory of the trace changes the
available questions.

[Schedule](../../Pinwheel/Collective/SensorSchedule.lean)
reduces correct readout to touching each of
three adjacent set differences. For example,
the first is [3,5). There is no limit on how
late one may start or how long one may wait.
The following classifications are exact for
the four signals in the table.

| Uncertainty | Equally spaced level tests | All possible (first, pitch) |
|---|---:|---|
| None | 3 | (3,11), (4,10) |
| Whole selection 0 or 1 tick late | 3 | None |
| Whole selection 0 or 1 tick late | 4 | (4,4), (4,5) |
| Each observation 0 or 1 tick late at the wire | 4 | (4,5) |

In [Delay](../../Pinwheel/Collective/SensorDelay.lean)
an extra delay i means observing the source
at t − i, with low before rise 25. Even a
decoder accepting multiple words per class
cannot improve these bounds. Pitch 4 gives
B32 either 1010 or 1100 when the whole
selection moves. Delay only the observation
at tick 12. It becomes 1000, the signature
of even. Pitch 5 has **one stable word per
class** in either case. With no regularity
constraint, the three reads 4, 7, 17 also
work. With two ticks of high pulse stretching
an odd selection can reproduce an even one
at *every* sample. The receiver cannot fix
that by changing its schedule.

These are theorems about level tests, not
general lower bounds on an event-driven
Pinwheel. They do not infer any of the
waveforms from sampled gate runs. Rebuild
with `lake --no-cache build Pinwheel.Collective.SensorDelay`.
Local receipts `show-clock-proof-01..03`
include the standard axiom checks in
`03/joint.log`.

### Paying for a new origin

What if the delay is two or more ticks,
but *all* of the selection moves together?
Look for a bound for any periodic sampler,
regardless of how many samples it can afford.
Compare this with one additional WAIT to
reset the local origin at rise 25. Can
three samples, with the same decoder, now
suffice? Try the extremes of the read window
and include the cost of keeping another word
resident. Use the same replay bounds and
new attempt names. Check an independent
derivation of the signals and programs at
the Ready step boundary.

## One more WAIT

A fixed periodic sampler is surprisingly
expensive here. Suppose that **the entire
selection** may start 0, 1 or 2 ticks late.
It then plays at its original speed. Times
are measured from the earliest possible
selection, after the common prefix. Even a
decoder accepting many codes for each answer
faces the following prices.

| Question | Exact answer for these signals |
|---|---|
| Fewest arbitrary fixed level tests | Five, for instance 1, 4, 5, 7, 17 |
| Fewest consecutive tests | Seventeen, from tick 1 through tick 17 |
| Other fixed pitches | None, even with unlimited tests |
| After acquiring rise 25 | Three, at 4, 14 and 24 from the new origin |

[Period](../../Pinwheel/Collective/SensorPeriod.lean)
proves the first bound. The pair odd +2
versus even +0 forces a read before tick 2.
Four more pairs require hits in disjoint
later windows. The five proposed reads
suffice. The proof of `pitch` goes further.
To distinguish odd +1 from even +0 requires
a read at 0 or 4. To distinguish odd +2 from
even +1 requires a read at 1 or 5. Combine
these with the early hit and the ordinary
even versus odd tests. The required gaps
have no common divisor greater than one.
[Regular.clock](../../Pinwheel/Collective/SensorRegular.lean)
classifies **all** periodic solutions. A
single unguarded, unstalled STREAM reads
every LOW + HIGH + 1 ≥ 3 clocks. Even
an arbitrarily large RX queue cannot fix
its pitch. These bounds apply to a level
decoder with a fixed origin. A multi-chip
bank, edge counter or data-dependent
schedule asks a different question.

Instead, aim for the low interval immediately
before rise 25 and WAIT for high again.
Change the disabled pulse from 237 to 233
LOW cycles and insert the same WAIT after
it. Each copy now spends five listener
words including HALT and receives three
bits. `aligned` proves that the same decoder
works for arbitrary **finite** common shifts
once this first high has been acquired.
The additional wait costs time. If the
selection never arrives an unbounded guard
never finishes. Stretching a high pulse is
still a different fault.

`--suite sensor_wait` passed 16 cases on RTL
in `show-clock-06`, then RTL and guard-03
gates in `07` (133.182 s). All 32 ledgers
were byte equal, 118,304 chip edges per
model. Digest
`b9a06a293ba5d00f51c41f53506edc26d63974bfb84fade14fd942fc8c8aac97`.
Include both signed 24-bit extrema, both
other modes and 0, 1, 2 or 64 ticks extra.
At the last point ready is 840, common lag
32. The observed bits are unchanged. The
listener finishes at 1,215. For A128 this
costs 19 commands and 4,667 occupied port
clocks. The 1,716 + 1,981 wall clocks
stay the same. `08` repeated the original
fixed-clock suite. Its 64 traces reproduced
`05` byte for byte. See `show-clock-tests-01`
for [four independent Python checks](../../test/test_collective_sensor_clock.py)
and `show-clock-proof-04..05` for the Lean
builds through `SensorRegular`. These stages
still treat the waveforms as input data.

### From a program to a waveform

The level decoder leaves two questions. Does
the existing sender really generate these four
waveforms? Does the added program on a second
copy really implement the claimed tests?

Use one [boundary](../../Pinwheel/Collective/SensorBorder.lean)
between instructions. At FETCH remember the
time, program counter, remaining cells and
received bits. A bit list is either still
being packed or [already in the FIFO](../../Pinwheel/Collective/SensorQueue.lean).
The execution has an installed image. It takes
ordinary Ready steps with no RX pop, RELEASE,
reset or reconfiguration. The useful interval
is from the accepted START up to the first
service after completion. Wire samples before
START can be arbitrary.

| Rule | Next FETCH and observations |
|---|---|
| [wait](../../Pinwheel/Collective/SensorWait.lean) from FETCH at t + 1 | Test the raw inputs from t on. A first hit at u within budget gives FETCH at u + 3. Hold the programmed pins over [t + 2, u + 4). |
| [pulse](../../Pinwheel/Collective/SensorCycle.lean) from FETCH at f | Put the first levels on at f + 1. With encoded durations l and h let p = l + h + 3. The second levels appear at f + l + 3. Fetch at f + 1 + p restores the first levels. No receive. |
| [receive](../../Pinwheel/Collective/SensorTrain.lean) from FETCH at f | Repeat at p clocks per cell, 1 ≤ n ≤ 32, starting empty. Cell i starts at f + 1 + pi and captures raw input 0 from f + l + pi. At f + 1 + pn the entire list is queued and remaining is zero. |
| halt | One tick from FETCH to completion. Idle pins and the queued word persist until host service. |

The durations here are **one less** than the
assembler arguments. Phases name two times
in an instruction. Either may drive high,
drive low or leave a pad disabled.
[Reservation](../../Pinwheel/Collective/SensorCell.lean)
and [capture](../../Pinwheel/Collective/SensorCapture.lean)
use the ordinary queue semantics at arbitrary
depth. No incoming TX, guard on the STREAM,
last-cell override or second chunk is needed
in this fragment. The table summarizes Lean
rules over actual `Ready.step` executions.
Local `show-clock-proof-06..12` build through
`SensorTrain` and check dependencies.

### Who supplies the clock?

[Loop.connected and transmit](../../Pinwheel/Collective/SensorLoop.lean)
close the sender circuit. Set t = 0 at the
acceptance of START. For every signed 24-bit
pattern, setting, nonnegative ready time d
and free generation-1 [initial state](../../Pinwheel/Collective/SensorLive.lean)
with an available tag and initially low
observed clock, **exactly one DOUT history**
is consistent with the two machines. This
includes either initial state of each input
sampler. Prior queue contents are replaced
by START. The unused raw pin reads high.

* The [digital peer](../../Pinwheel/Collective/SensorPeer.lean)
  sees a count of *previous* rising edges.
  It holds high before d. Thereafter count
  zero gives low, 1 through 24 supply the
  bits in order, and 25 or more gives high.
  The next mode is unknown to this peer.
* Supply a [candidate trace](../../Pinwheel/Collective/SensorSource.lean)
  to each compiled program. From the
  [body](../../Pinwheel/Collective/SensorBody.lean)
  derive rise one at d + 4, a six-high,
  four-low train and all 24 bits in RX.
  FETCH at d + 244 already drives high.
  The final guard in A128 tests the data
  from d + 243. An old one gives a hit.
  An old zero gives **two misses**, then
  a hit from d + 245. Each extra
  [select pulse](../../Pinwheel/Collective/SensorTail.lean)
  contributes eight high and four low,
  so later guards always hit immediately.
  [Transmit](../../Pinwheel/Collective/SensorTransmit.lean)
  gives the entire pin history and retained
  successful read through any idle suffix.
* Feed the resulting clock back to the peer.
  It returns the proposed data at every tick.
  Two different solutions would have a first
  difference, but the peer sees the same
  earlier rises there. [Edges.selected](../../Pinwheel/Collective/SensorEdges.lean)
  counts exactly 25, 26 or 27 rises at and
  after completion.

The active replay script numbers clocks from
the start of the START frame. Subtract **90**
from both its ready index and the trace clock
to use the theorem. A raw input may change on
any clock in Ready. The one-tick clock-to-data
response is a specific digital peer assumption.
These proofs stop at the installed Ready image.
Local builds `show-clock-proof-13..20`.

### The two-chip theorem

[Trial.solve](../../Pinwheel/Collective/SensorPair.lean)
gives joint observations on a pair of Ready
executions. Choose either queue depth, both
free initial states, the data and gain, any
of five installed listener programs, the
ready time, common lag and extra gap. It
supplies the unique peer data satisfying
the connection. On that data the sender
and listener both retain the specified
word and complete. **Every** listener drive
is disabled from the first state after
START. The sender's edge count identifies
the next mode. Sampling the actual listener
input at the predicted times gives the same
list as its queued RX chunk.

* [Tap](../../Pinwheel/Collective/SensorTap.lean)
  inserts the delay during the low interval
  after pulse 24. This is an external timing
  experiment. No participant knows d. With
  extra = 0 this is just transport delay.
* [Reader](../../Pinwheel/Collective/SensorReader.lean)
  compiles each program. [Acquire](../../Pinwheel/Collective/SensorAcquire.lean)
  checks that after 236 clocks spent on a
  disabled pulse, the second WAIT first
  examines tick **238** relative to rise one.
  Ticks 236 through 239 are low. This WAIT
  sees the next rise and the original triple
  remains aligned. [Words](../../Pinwheel/Collective/SensorWords.lean)
  ties the sample positions to the reply.
* [Decode](../../Pinwheel/Collective/SensorDecode.lean)
  proves the exact range of uniform delays
  over which every nominal code is preserved.
  Zero extra for three, early and full. Zero
  or one for four. Every finite extra for
  wait. In particular it checks the three
  failure types in the digital experiment.
* `Trial.preset` uses `Trial.deadlines`
  to bound the time of a
  retained completion by 1,021 and 1,125
  after acceptance for d ≤ 750, lag ≤ 32
  and extra ≤ 64. The host starts its read
  at 1,150. The counts show an upper bound
  on when a result is available. They do
  not model the transport frames. The
  general alignment theorem has no host
  service deadline. A late reply may fall
  outside this particular script.

Run `lake --no-cache build Pinwheel.Collective.SensorDecode`.
Local `show-clock-proof-21..26` include the
dependencies in `26/joint.log`. No proof
of the physical link, synchronizer aperture,
converter timing, emitted RTL or gate
equivalence follows from these Lean results.

### Check your edit

```sh
python3.12 -B scripts/demo-programs.py --clock
python3.12 -B scripts/demo-programs.py --clock A64 --reader three --extra 1
python3.12 -B scripts/demo-programs.py --clock A64 --reader four --extra 1
python3.12 -B scripts/demo-programs.py --clock A64 --reader wait --extra 64
```

Use `--value` for a signed 24-bit sample,
`--ready` for tick 256 through 840 of the
script and `--lag` for a common shift of 0
through 32 clocks. The extra gap affects
the observer alone. The other choices for
`--reader` are `early` and `full`. All
five cases compile to the same target.

Each run leaves both binary pin histories
and a Lean file. It applies [check](../../Pinwheel/Collective/SensorCheck.lean)
to the **specific** programs just exercised.
The equality includes idle levels and
enables, upload words, counts, pulse count,
sample indices, completion bounds and RX.
A legal but incorrect name passes only when
it really does name that RX at nominal timing.
For the five presets an unrecognized word
lies outside all four nominal signatures.
For a general plan a collision also gives
no unique name. The proof relates
the quoted numbers to the two-deep Ready
model. The [Python harness](../../scripts/collective/demo_clock.py)
provides the numbers and separately checks
the Icarus runs.

`show-clock-proof-27` built the check.
`show-clock-edit-01` passed digitally but
its generated Lean needed to expose the
name predicate before deciding equality.
`02..05` covered all five readers, both
signed extrema and B32 outside the code.
See `show-clock-claims-01`. The negative
test `show-clock-negative-01` mutated one
field at a time in the tour's Check.lean.
All eight changes failed at the expected
equality, covering upload, sample index,
completion, RX, decoded name, delay, count
and idle drive. `show-clock-edit-06` took
11.6 s for the three-act RTL run with the
clock tour. `show-check-clock-edit-06` checked
the combined clock and repair claims.

## Program the tests

Can a visitor specify sample times, see what
breaks and repair the program with a proof?
Try lowering all choices of first sample,
period and count supported by the Python
reader. Preserve the five existing programs
and nominal lookup. First vary schedules
with one through four samples, first ≥ 3
and period ≥ first. Include choices that
collide even without delay. Give an explicit
ambiguity or a checked decoding guarantee
over **all** four settings and a range of
unknown extra delays. A replay of one good
label alone would miss this distinction.

Try to derive a fastest reliable program
for zero, one and two ticks of delay. Price
the wait, the extra RX bit and the lookup
separately. In particular, what happens if
the host ORs the middle two bits of the
four-sample result? For any claim of
optimality specify which listener family,
decoder, time origin and delays are in scope.
Compare a common slip with an independent
change of each sample. Keep the direct wire
test, an edited program that fails and one
that improves. Do not ascribe a calculation
by the decoder to the chip.

Use the earlier clock replay limits per
attempt with fresh `show-clock-*` names.
For finite checks allow up to 500,000
schedules or examples per partition, 10
minutes, no external service. For Lean keep
the same one-thread local checks and require
that the earlier generated proof still runs.
Preserve the host deadline. Use the prior
offline workflow for edits on the page.

`show-clock-search-01` compared 420
progressions. Eight worked at nominal
timing. The middle OR recovered both
one-tick cases for (4,4,4) and (4,5,4).
It also merged settings on (4,10,4) and
(3,11,4). One tick of delay applied to
*just* the observation at 12 still defeats
the faster of the two working programs.

The four-probe limit on this search looks
artificial. The minimum period is three.
Probe 15 can be reached exactly by **five**
tests instead of four. Extend the question
to every positive number of probes and
every realizable first sample and period.
Try to classify *all* such clocks by the
shortest prefix that still decodes. Compare
the Pareto boundary in RX count and time.
Allow up to one 32-bit RX chunk in a
hardware test, including any prefix bits,
and retain the active host read deadline.

### Seven prefixes are enough

Suppose the listener already has an origin
for the selection. It takes n samples at
s, s+p, …, s+(n−1)p. Let **3 ≤ s ≤ p**,
as in one receiving STREAM row. For an
unshifted selection the following list is
complete. Every successful schedule starts
with one of these prefixes, and every
extension of one still works. There is no
upper bound on s, p or n in the proof.

| First | Period | Minimum count | Stream ticks | Unknown common 0–1 | Independent 0–1 |
|---:|---:|---:|---:|:---:|:---:|
| 3 | 3 | 5 | 15 | | |
| 3 | 4 | 4 | 16 | | |
| 4 | 4 | 4 | 16 | yes | |
| 3 | 5 | 4 | 20 | | |
| 4 | 5 | 4 | 20 | yes | yes |
| 4 | 10 | 3 | 30 | | |
| 3 | 11 | 3 | 33 | | |

**One decoder works whenever any decoder
can.** Keep the first five samples at
period 3, four at periods 4 and 5, and
three otherwise. Return the first bit,
the OR of all the interior bits and the
last bit of this prefix. The answer is
always one of the same four words 000,
100, 110, 111, in order from odd to A64,
under the corresponding assumptions.
This postprocessing happens **after**
service. It can ignore every later sample.

* [Basis](../../Pinwheel/Collective/SensorBasis.lean)
  uses the three gaps between the nested
  signals. To hit the first, s is 3 or 4.
  The second is reached by the fourth
  sample at the latest because p ≥ 3.
  That leaves only seven possible periods.
  Testing the third gap gives the table.
* [Prefix](../../Pinwheel/Collective/SensorPrefix.lean)
  compares odd one tick late and even on
  time. Sample 4 is mandatory, so s = 4.
  A common slip must also work with start 3.
  This leaves periods 4 and 5. Slip only
  sample 12 in the B32 trace and **every**
  extension at period 4 still collides
  with even. Period 5 keeps its first four
  bits correct under independent errors.
* [Compress](../../Pinwheel/Collective/SensorCompress.lean)
  proves both equivalences `universal` and
  `universalEach` for any delay bound. The
  forward implications construct the same
  code even when the raw words change. At
  period 4 the two middle bits can trade
  places under common slip. Their OR stays
  put. The reverse implications follow
  from injectivity. At two ticks of
  uncertainty both sides are impossible.
* [Cost](../../Pinwheel/Collective/SensorCost.lean)
  characterizes every feasible pair of
  upper bounds on count and stream time.
  With no slip the minimal pairs are
  (3,30), (4,16) and (5,15). With common
  slip only (4,16) remains. Independent
  slips require (4,20). The receiver
  completes five ticks after this
  stream budget measured from its
  selection origin. Reacquiring that
  origin with a second WAIT costs a
  word and moves the deadline with
  the delayed selection.

These results allow any decoder on the
recorded selection samples. The bounds
do not apply to other inputs, to other
information about the delay or to a
program that changes its timing during
selection. Independent errors are a
mathematical experiment on the sampled
bits. The cable simulation inserts a
single common delay.

Local `show-clock-proof-28..31` built the
four modules. The last `joint.log` records
the usual three axioms. Reproduce with
`lake --no-cache build Pinwheel.Collective.SensorCompress`.

### One execution theorem

[Plan](../../Pinwheel/Collective/SensorPlan.lean)
represents the first sample, period and
count directly. The two stored durations
are first − 3 and period − first. Both must
fit in eight bits. Count includes any prefix
and must fit one RX chunk. The three choices
of reference are the first data pulse with
24 extra samples at period 10, a fixed timer,
or a new WAIT at the end of the data.
The five original programs are instances.

[Words](../../Pinwheel/Collective/SensorWords.lean)
keeps the exact prefix too. First = period
= 10 puts prefix bit 24 **at** the nominal
rise of pulse 25. It need not stay constant
under extra delay. Dropping the 24 prefix
bits still leaves exactly the selection
sequence in the proof. The initial lower bounds
concern that sequence. The argument below
also closes the prefix case.

For d the ready time *since START acceptance*,
the [listener](../../Pinwheel/Collective/SensorPair.lean)
finishes at d + 249 + lag + period × samples,
adding the extra slip if it waits again.
Here samples counts only selection tests.
`Trial.deadlines` allows 94 ticks for the
last product plus any reacquisition delay.
The five presets fit in that envelope under
the original delay limits. A longer custom
program must still finish in time for the
actual host read.

Local `show-clock-proof-32..38` built the
general compiler and execution proofs.
Direct reduction of the fetch on symbolic
rows hit the Lean heartbeat limit. Use
`Compiled.program_fetch` on the verified
source list instead. `38/joint.log` checks
the axioms. `show-check-clock-generic-01..02`
rechecked the original generated Lean for
the default tour and the four other clock
edits without regenerating it.

### Compile from a timing budget

The best time has a simple form. Measure
from the predicted arrival of rise 25,
240 ticks after rise one reaches the tap.
Let D bound a common extra delay in the
low gap. Require all four labels from the
entire returned word alone, for every
integer delay in [0,D].

**The minimum worst-case time to retained
completion is D + 20 ticks.** Minimize
uploaded listener words next.

| D | Reference | First | Period | Count | Listener words |
|---:|---|---:|---:|---:|---:|
| 0 | Timer | 3 | 3 | 5 | 4 |
| 1 | Timer | 4 | 4 | 4 | 4 |
| 2 or more | New WAIT | 3 | 3 | 5 | 5 |

On an A64 read at the largest slip, the
word is complete **four clocks before
rise 27 reaches the tap**. The shape of
pulse 26 already distinguishes the longer
program. This is an early retained word.
Actual host inspection still waits until
tick 1240.

[Return](../../Pinwheel/Collective/SensorReturn.lean)
closes the possible prefix loophole. A plan
that distinguishes all classes even at zero
delay must choose first 3 or 4, where every
preliminary sample precedes selection.
The prefix then gives no information about
the delay either. `Plan.complete` relates
separation by the full word to the simple
three-bit rule above. [Margin](../../Pinwheel/Collective/SensorMargin.lean)
gives the exact range for every plan.
[Fast](../../Pinwheel/Collective/SensorFast.lean)
proves both the lower bound and the choice
at ties among **these three forms of
listener**, including the 3-word variant.
It concerns completion in the Ready model,
not the first time a human with a scope
can guess the answer.

[Certificate](../../Pinwheel/Collective/SensorCertificate.lean)
can check the concrete RX, nominal lookup,
compressed answer, service deadline and a
pair of whole words colliding at the first
failing delay bound. A plan reacquiring the
edge and covering every bound has no such
pair. Large mathematical delays can violate
the separate service deadline.

`show-clock-proof-39..42` built these
modules. Recheck with `lake --no-cache
build Pinwheel.Collective.SensorCertificate
Pinwheel.Collective.SensorFast`. See joint
axiom checks in 41 and 42.

### Test the bound

`show-clock-search-02` computed the words
including delayed aliasing and two full
32-bit captures. Test the three optimal
programs and both full-chunk controls
in `--suite sensor_fast`, eight timing
choices by four settings. On A64 compare
the pre-edge BUSY fall to rise 27 on the
actual tap. Check the pitch-four aliases,
an unknown name in the nominal table, the
24th prefix sample and finishing at the
scheduled READ boundary. Check RTL before
functional gates. Use a maximum 32 pairs
and 500,000 combined chip edges per model.
Check every edited program in Lean. Hold
the input files and tools fixed over the
comparison. Preserve failed attempts.

`show-clock-unit-01` checked seven Python
tests with independent literal waveforms.
The basis test spans 2,160 schedules at
counts up to 32 and periods through 27.
The fastest test checks delay bounds 0
through 64. Reproduce with `python3.12 -B
-m unittest test.test_collective_sensor_clock`.

### Try another program

```sh
python3.12 -B scripts/demo-programs.py --clock A64 --reader fast/1 --extra 1 --prove
python3.12 -B scripts/demo-programs.py --clock B32 --reader 4/4/4 --extra 2 --prove
python3.12 -B scripts/demo-programs.py --clock A64 --reader 3/3/5/wait --extra 64 --prove
```

`fast/D` asks for a design. `--extra`
changes the actual delay, independently.
`4/4/4` gives first test, period and count.
Append `/wait` to reacquire the edge or
`/full` at period 10 to use the 24
preliminary samples. Keep at most 32
samples altogether and finish by tick
1240. Read `--reader 4/4/32 --lag 32
--ready 831` for a boundary test. Raising
831 to 832 should be refused before
simulation.

The [CLI](../../scripts/collective/demo_clock.py)
quotes each program and its actual record.
The short solver in [Python](../../scripts/collective/sensor_clock.py)
looks for **two settings generating the
same complete word** in increasing order
of delay, through two clocks. Lean checks
its verdict by the classification, including
the collision word when one exists. The
executable search is independent of the
seven-prefix formula. The packed code can
look valid outside its guarantee. Use the
bound even for a decoder that happened to
return the right answer.

* `show-clock-claims-fast-01` could not
  synthesize a decision procedure for the
  optional collision. `show-clock-proof-43`
  added the two cases. `show-clock-claims-fast-02`
  passed all 32 generated claims. Proof 44
  and claims 03 added checks of the true
  label and whether this delay is covered.
* `show-clock-negative-fast-01` changed
  one quoted field at a time in test 10,
  B32 one tick late. The original passed.
  Lean rejected ten edits covering code,
  margin, true and decoded labels,
  coverage, collision word, delay,
  label, missing collision and design
  allowance.
* `show-clock-unit-02..03` passed 15 tests.
  `show-clock-fast-edit-01` ran 13 CLI
  commands with `--prove`, including both
  8-bit durations set to 255, a collision
  without delay, the full RX chunk and the
  five-preset tour. `show-clock-refusal-01..02`
  verified ten diagnostic exits before
  simulation. The second run includes the
  earliest missed deadline, 1241 > 1240.

The direct **pin comparison** at `8908b532`
ran in 261.115 s. `show-clock-fast-01`
records all 32 pairs, 236,608 chip edges
per model, result SHA-256
`dfcbbfba1aa7d2ea811ae9bb62975f3d9a2f8a44eb79ea28d4370f8586e77d4e`.
The tool sources and local guard-03 inputs
are listed in `inputs.json`. As before,
use `scripts/check-collective.py` with
`--suite sensor_fast` and the same pinned
model arguments, or omit both model
arguments to rerun RTL alone.

`show-clock-pins-fast-01..02` recovered
the edges from the separate pin files.
02 compared every byte of RTL with the
functional gate traces. At A64, ready
840 and lag 32 the pre-edge observations
in script time were as follows.

| Reader | Extra | Bits | BUSY low | Rise 27 at tap | Decoding |
|---|---:|---|---:|---:|---|
| fast/0 | 0 | 11011 | 1136 | 1140 | A64 |
| fast/1 | 1 | 1101 | 1137 | 1141 | A64 despite an empty nominal lookup |
| fast/1 | 2 | 1101 | 1137 | 1142 | Same word as B32 at this delay |
| fast/64 | 64 | 11011 | 1200 | 1204 | A64 |

Checking only A64 at two ticks of extra
delay would suggest success. The B32
control also produces 111 after compression.
At 32 samples, ready 831, period 4 and
lag 32, BUSY cleared exactly at 1240.
With 24 prefix bits, first 10 and one
extra clock, prefix bit 24 was zero
instead of one. All of this is digital
evidence with the stated peer.
