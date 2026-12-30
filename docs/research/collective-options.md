# The first time everyone can make it work

Question opened at `31783546`. What should we build with a
[closure](collective-closures.md) that uses one grant twice?
Try to make a decision on real private inputs economically,
including fresh data, feedback, readout and cold startup.
Return to [finding a common time](collective-protocols.md#first-decision-december-30)
with **different alternatives for different requirements**.

## Offers

N candidate windows, k requirements each. A requirement
might concern a joint operation that can be skipped with
any participant's permission. If everyone insists, all
must agree on an implementation. Each participant may

* waive that requirement for that window, or
* insist and name **any subset** of m acceptable options.

An empty list is allowed. The choices of implementation
are independent across requirements. The task is to
find a window where each requirement either has a waiver
or has a **single** option accepted by everybody. Try to
find the first such window with no intermediate host
decisions. Use the simpler yes/no problem for lower bounds.
An identical problem models finding a configuration that
passes every mandatory check, each with several witnesses.
There is no tie-breaking or witness selection in the task.

For each window take one always-lit state per option and
one initially absent state z. Use one group per requirement.
Connect an option to its group if everybody approves.
Connect z if everybody insists. A closure adds z exactly
when all active groups have an approved option. Once added,
z remains. There is no need for option states to store
anything, so omit their return paths. In fact z can connect
outward unconditionally. This changes the group history
after success but has no effect on the result. As long as
z is high, it alone reaches **all** groups. This frees the
outward use of the demand wires for a second job.

## A timed three-value offer

For option zero send two consecutive symbols on one wire.

| Local input | Early | Late |
|---|---:|---:|
| Waive | 0 | 0 |
| Insist, reject option zero | 0 | 1 |
| Insist, allow option zero | 1 | 1 |

Wire resolution computes the lesser of these three values.
Feed early into the outward direction and late into
the return direction. Other options need one binary
grant each, set to zero on waiver. Each owner provides
m wires per requirement. No owner evaluates the aggregate.
Compare the [three communication models](collective-dimension.md)
and the [serial conversation](collective-formulas.md).

## Proposed pin experiment

Stay on the existing guard-03 interface and two-word
programs. Begin with m=2, k=8, two owners and N=512.
Use fixed private offer tables and flip a **single** bit
in one owner's data at one window. Require identical
wiring, control words, initial state and service times.
Try an earlier and a later solution to distinguish an
accumulating decision from a final sample. Charge all
commands, raw symbols, wiring, observations, worst-case
waiting, and clocks through release. Compare with the
deterministic worst-case cost of deciding just existence.
Give a fair parallel alternative too.

1. At t=352+8j take the early reading and at t+4 the
   late one. Supply the first option at period four
   starting at t−1. The remaining options use period
   eight with duplex readout. Use unused output pins of
   the latter to clock the global outward strobe, z
   and the k separate group buses as in the closure
   experiment. Guard pulses arrive four clocks later
   and last two. One guard per option and group pulls
   the group low on a joint approval. One per group
   pulls z low if an unreached group has joint demand.
   On each outward strobe a high z can inhibit three
   separate group lines per guard. Start one returning
   guard late to inhibit z in the first window only.
2. Append a blank of all zeroes. Read z at every t+1
   including the last blank. RX alone should reveal
   the first success or show none at both owners.
   z can fire outward during the blank. It cannot have
   fired during the first data strobe. Thus N+1 credits
   should suffice for every guard.
3. Try to **double the clearing rate**. Let E=352+8N
   denote the start of the blank. At E+4 begin clamping
   each group with low duration 2 and high 1, giving a
   one-tick release every four clocks at E+6+4i. Do
   the same on z and the global strobe two ticks later.
   The two guard populations should consume remaining
   credits at their maximum rate. Each population's
   adverse pulses land in the other one's closed gaps.
   Test a tie and a one-tick failure. Inspect individual
   fall times and all returned bits.
4. Expect 32 TX chips (16 fast and 16 duplex), 27
   waiting guards and four timed clamps. Compare the
   whole cold schedule with the previous synchronized
   programs. This uses wide parallel I/O. There is no
   claim against a conventional gate network of similar
   width or about the speed of a physical board.

Use the same local limits as [the closure experiment](collective-closures.md#proposed-physical-experiment).
Allow two million initial source chip edges, one
simulator/search, up to four simulator processes and
at most two million live cases per search partition.
Use fresh tags under `build/collective/`. Seek Lean
arguments independent of execution, including the
serial and timing bounds. Choose any subsequent RTL
and frozen gate panel after the source probes. No
physical changes, publication or changes to the entry.

### Clearing phase correction

Before the new pin run, apply the
[closure experiment](collective-closures.md) boundary rule.
The first clamp tick is already low, followed by two low
ticks. Expect the group release at E+7+4i and both outward
releases at E+9+4i. Test whether 0, 1 or several solutions
change the measured clearing time. In particular if success
first occurs at j (or j=N if absent), z should inhibit the
groups on exactly N−j outward strobes including the blank.
That predicts a completion timestamp affine in the **index**
of the first solution, observable without reading the RX data.

### Return an implementation for every requirement

A second wiring should return a usable witness, at no
increase in chip count. In the first wiring use RX on
the two slow input banks to read z and the group history.
In a second version use **all** slow RX ports to read
their own resolved option-one lines. Each owner then
has all the joint option-one approvals. Read just the
BUSY fall of a z-to-group guard on a shared timebase
to select the correct row. Choose option one where the
resolved grant is high and option zero elsewhere.
This must work at every winning row, since a requirement
without a waiver there must have at least one joint
approval. Either option may be named for waived items.
Exercise ties and distinguish earlier and later successes.
Use the [forced temporal code](collective-rigidity.md#the-temporal-code-is-forced-too)
without modifying any programs for the new readout.
Charge the additional external observation and any
local processing. This is a stronger output than the
original decision question.

### Proof split

Try to prove the decision, first index, witness and
completion law for all inputs, separately from testing
the host scripts. Keep arbitrary unreduced local tables.
Tidying an all-waived window preserves existence but
**can lose the first working date** and earlier possible
choices. Use the raw two-phase offer. Try to reduce the
timing assumptions down to the actual waiting stream
instruction with command and wiring contracts, including
the change of clearing frequency and one-credit boundary.
Check precisely which wires must be stable one tick
after the first contact in a strobe. A missed first
test can be retried on the second tick.

## The output laws

[Read](../../Pinwheel/Collective/OptionsRead.lean)
takes arbitrary raw tables. Earlier and later thresholds
on the selected option give the joint grant and joint
demand respectively. After the outward pulse, the
returning guard of b sees a high bus exactly when
neither z nor any common option has reached b. It
can then fire precisely when everybody insists. Thus
the next z is the old z OR the current window's success.
The proof includes the implementation selector with
two options.

[Prefix](../../Pinwheel/Collective/OptionsPrefix.lean)
proves that the state read at j is high iff the first
solution precedes j. Use N if there is none. If the
first index is r the number of outward z events
through the blank is **N−r**. That leaves r+1 guard
credits, including the final hit. The planned clearing
contacts therefore give a fall at E+9+4r+4.

[Bridge](../../Pinwheel/Collective/OptionsBridge.lean)
relates this state sequence and count to exactly the
first date used in the [serial result](collective-formulas.md#yes-at-these-dimensions).
It proves each jointly required operation gets an
implementation accepted by both owners. These are
proofs of the two-pass equations, conditional on the
samples, initialization and counting behavior.

### Reuse the strobe proof

Before working below the recurrence, try generalizing
the existing [strobe cell](../../Pinwheel/Collective/Strobe.lean)
by the encoded low duration with its current default.
Keep its five-tick pulse clients (including traversal
and game labelling) working unchanged. With duration
zero expect two-tick pulses at t+4 and t+5 for
nonfinal matches at raw t, testing again at t+4.
The last hit drives only t+4. Check the tail including
possible overlaps when the opposing population hits
two clocks later. Use the same local proof and replay
limits, without changing the Ready machine.

## Source result and replay choice

[Offer compiler](../../scripts/collective/options.py),
[host scripts and wiring](../../scripts/collective/option_pins.py),
[tests](../../test/test_collective_options.py).
The eight selected sessions passed against the simultaneous
source machine. Run the same `option_start`, `option_controls`,
`option_sweep` and `option_plans` against RTL and frozen
functional gates. Budget 2 million chip edges in each
model, predict 1,983,924. Same resource limits, one run
with up to four simulator processes. Require identical
suite bytes and source records except replay metadata.
Make the observed equality of all runtime reply packets
in the two witness cases an assertion for the replay.

### One edge selects a different plan

Both parties can take any window **on their own**.
Two private masks that each have a solution can still
be incompatible. In a synthetic 512-window problem we
arranged at least one conflict in every window. At
347 the conflict on item 5 was {1} versus {0}.
Turning on option zero on the first side (TX bit 694
at chip 5) made 347 the sole solution. The first
two rows below use RX alone to read the first success.

In the last two rows change only the readout wiring.
Use the same two-word programs. Each duplex transmitter
now listens to its own option-one bus. The late case
reuses every private word from the previous run.
Then let the second owner waive item 2 at window 19.
This changes two transmitted bits on that side and
no other inputs. It also leaves every **joint**
option-one grant unchanged. Both wins remain.

| Session | Working windows | First index returned | BUSY fall | Choices returned |
|---|---|---:|---:|---|
| option-miss | none | 512 | 7,245 | — |
| option-hit | 347 | 347 | 6,585 | — |
| option-plan | 347 | 347 | 6,585 | 10101000 |
| option-prior | 19, 347 | 19 | 5,273 | 10010001 |

Times include the 736-clock boot and are zero-based.
The recorded BUSY is the public post-edge signal on a
feedback guard. There are three copies, all give the same
time. Only one need be timed and shared. Decode r by
subtracting 5,197 and dividing by four. Select row r
from the eight duplex streams. A duration-one reader
sees the previous row, so read one position further
in that stream. The blank makes this possible on
the last row too.

In the two witness cases **all 702 runtime reply
packets are identical**. This includes reads,
acknowledgements and final releases. The first owner
even sent the same inputs in both cases. The timing
change of 1,312 ticks selects a different eight-bit
assignment from the same local data. It is impossible
for that owner to solve these two instances from its
own input and the reply packets alone. Other pin
observations can differ. We are not claiming the
one measured fall is the only observable difference.

### Physical and host costs

Each large case uses 63 modeled chips. There are 16
fast and 16 duplex sources, 16 option detectors,
8 returning detectors, 3 copies of the feedback guard
and 4 timed clamps. There are 26 ideal data and
state nets (16 offers, 8 groups, common clock strobe
and z). Also needed are clock and reset, independent
quad host service, and a timed BUSY observation in
the witness version. There are 24,576 data bits
plus 48 blank bits across the sources and 8,208
captured bits across the receivers.

| Charge | Per large session |
|---|---:|
| Two writes and commit per chip | 189 requests |
| Start and release per chip | 126 requests |
| Bulk transactions | 576 requests |
| Sum of host service clocks for the 891 transactions | 220,023 |
| Last sampled RX time | 5,185 |
| All final RX data replies complete by | 5,602 clocks |
| All releases complete by | 7,495 clocks |
| Model edges including boot | 472,185 |

The cold wall time is less than 9,512 serial bit
times if a bit and a model clock cost the same. It
is **not** less aggregate communication. In particular,
give the two parties 8 binary lanes in each direction
and let each send a dense 9,511-bit index to the other
simultaneously. At one bit per lane per tick the
payload takes 1,189 ticks. At the eight-clock duplex
period in this experiment the same payload would take
9,512 clocks before framing. Give them 16 lanes each
way and that last number drops to 4,760. Each would
also have to encode, decode and compute locally.
These are bandwidth calculations, not measurements
of a competing implementation. A parallel gate
array can of course do the Boolean test directly.

The tiny controls identify a material sensitivity.
One tick of lag on the follow-on offer in a waiver case
worked. One tick of lag between the approval pulse and
the group in a singleton test gave a false failure.
The returning detector could already commit on the
leading tick. Every transaction still succeeded.
This protocol assumes aligned digital signals. The
real sample and propagation budget is unmeasured.

[Alternating guards](collective-alternating.md#result-at-the-guard-interface)
now proves the feedback and both bank completion laws
from the Ready instruction under pin contracts.

## Replay and limit

All eight sessions passed RTL and the functional
guard-03 gate replay at `086d8ac9`. Each model checked
1,983,924 chip edges. The four pairs of suite records
were byte-identical. All eight source hashes and fields
matched the initial source trials apart from replay
metadata. That includes the single-delay wrong result.
[Receipt](journal.md#first-window-replay-december-30).
The [assignment theorem](collective-alternating.md#at-the-receiver)
now covers the local decoder down to the exported RX
bits, under service and wiring assumptions. Try
[staggering the clocks](collective-skew.md) to remove
the dependence on exact alignment.
