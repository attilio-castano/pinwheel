# Seven chips, two wires, two ways to compute one rule

Join [Cooperate](collective-fold.md) to
[Survive](collective-showcase.md#seven-device-comparison).
Keep the devices powered. Change the programs
over the ordinary quad ports. Keep every wire in
place through the whole experiment. Start from the images
already checked for these two acts.

## The experiment

Each of the first six devices has a bit. Ask
whether at least one of the first three **and**
one of the next three say yes. First install it
as one of the 2⁶⁴ lookup tables. Then specialize
to the [resident vote](collective-echo.md), with
the seventh proposal fixed to no. That same chip
should agree with the old lookup in the
fault-free case and the other six should learn
the answer too. Finally let the seventh proposal
vary and one voter misbehave. The earlier
lookup assumes honest senders throughout.

Can we do this *without changing even the
images* of either earlier design? The table
used one pulled-up wire, the vote two. Trace
what each program can actually observe at each
time, then ask which wires can preserve those
observations together. Prove a sufficiency
result all the way to the two installed
programs. Ask for a converse at a specified
observation boundary. Look for a wiring that
preserves the vote but loses the table.

Number ports from zero. Ports 0–2 drive only
A, 3–6 drive only B. All drive on output
zero, with all other outputs disconnected.
Try giving the table and the reader B on input
zero and A on input one. Give the other five
the opposite order. In the ballot the test
for both low should be indifferent to order.
For the table, the marker and the data need
to be visible on the *same* lane. Try every
three/four split and both pin orders at every
device. Keep the standard wiring for the
original demos and show the alternate wiring
explicitly.

Use independent fixed delay 0–2 on the table
with the same optional third tick on the
marker-to-reader path. For the vote start
with five LOW clocks, check honest delays
through three and require a common faulty
contribution at the first contact. Try the
same one-clock error in the lookup, its
repair, a specialization, a faulty intervention
on a split vote and the two unanimity cases
in one continuous trace. Count reconfiguration
as well as computation. Charge all host
frames, waiting time, data and clock lines.
In the presence of faults this is a digital
switch substituting one contribution, never
an electrical fault or a place to bypass
ordinary port checks.

## Limits and evidence

Fresh `two-*` or `show-two-*` attempts in
`build/collective`. Same proof and finite
comparison limits as the [language
study](collective-language.md#comparison-contract).
First pilot one continuous trial on connected
RTL. Check upload, tags, bus resolution at
every step, expected responses and deadlines
independently. Add negative controls and a
selected functional gate comparison if it works.
Use the [showcase](collective-showcase.md#short-path-to-test)
short limits, one million chip edges and ten
minutes per backend per comparison, at most
four simulators, one main workload at a time.
Keep the existing Lean bank's refusal to
change images mid-run. Distinguish installed
program theorems from evidence for the warm
host sequence. No claim about actual pin
timing. No change to the competition candidate.

## The six necessary paths

A WAIT for the first low consumes the samples
from arming through contact. A receive consumes
one sample. The seven programs together require

    0 → 1    1 → 2    2 → 3    3 → 5    4 → 6    5 → 6

on the receivers' first inputs. In each of
these windows only the indicated sender can
possibly be active. For any set of connections
the observed high bit is therefore

    (sender omitted) OR (original high bit).

This formula includes the case of delays through
three on the marker-to-reader path. To see why
each connection matters, use the low at contact,
or use the all-zero table for the final read.

[Support](../../Pinwheel/Collective/SingleBusSupport.lean)
proves `essential` in both directions. The
converse concerns these observations of the
specified transmissions for all rules. It
does not exclude computing some answers with
fewer connections or a different schedule.

[Roles](../../Pinwheel/Collective/SingleBusRoles.lean)
now uses just this contract. [Pins](../../Pinwheel/Collective/SingleBusPins.lean)
uses the ordinary bank sampler. Each driver may
reach at most one lane per receiver, keeping
the spare lane high at the final contact.
[Closed](../../Pinwheel/Collective/SingleBusClosed.lean)
proves the full result for every such wiring
that keeps the six paths on input zero.
On other clocks even a high input can become
low. The proof permits a different history
on both samplers.

Local `two-proof-01..04` and `show-check-two-01`.
The first joint import at 01 ran before the
object was ready. 01a checked both results
after the build. Standard axioms. The old
seven-case tour proof passed unchanged.

## One reset and two changes of program

[Install](../../scripts/collective/two_wires.py)
builds the entire session before the simulator
starts. [Inspect](../../scripts/collective/two_pins.py)
checks frames, enables, busy periods, contacts
and receipts. The optional switch on port 0
is disconnected until transfer 4. It substitutes
for one output, including between trials.
All other chips and ports continue running.
Global clocks count from zero and intervals
are half open.

| Transfer | Generation | START frame begins | RELEASEs all over | Request | Result at x = 8 |
| ---: | ---: | ---: | ---: | --- | --- |
| 1 | 1 | 9,311 | 12,532 | 28 clocks per pair | row 9, wrong yes |
| 2 | 2 | 21,842 | 25,127 | 29 clocks per pair | row 8, no |
| 3 | 3 | 26,107 | 27,093 | ballot with seventh proposal no | seven no |
| 4 | 3 | 27,093 | 28,079 | same with sink only at +6 | six honest yes |
| 5 | 3 | 28,079 | 29,065 | all no with permanent sink | six honest no |
| 6 | 3 | 29,065 | 30,051 | all yes with permanent release | six honest yes |

Times +6 and +14 on the ballot count from
acceptance, 90 clocks into START. At +6
one short intervention can turn a split vote.
At +14 it is long gone and the honest drivers
sustain yes by themselves. For **every** x
the late 28-clock lookup and the short
intervention have the same effect on the
answer, as though x were `x | 1`. The first
violates the lookup specification on 8, 16,
24, 32, 40, 48 and 56. The second is legal
in a split vote. Consensus with honest
unanimity gives no majority guarantee.

**A pin swap that gets through.** Swap the
two inputs only at 5. Now 5 cannot hear 3.
All the A pulses are over before tick 448.
After 255 misses BUSY falls at 704. No table
pulses follow. Port 6 reads a perfectly formed
one in both trials. Nothing in that RX bit,
its CRC or the table owner's RELEASE receipt
reveals the loss. Inspect the owner's retained
state *before* RELEASE, alongside RX. This
costs 248 active port clocks per lookup and
zero extra wall clocks with this host. Both
inspections now show FAULT. Discard both
answers. The vote is unaffected.

Local `two-rtl-01..02` are the first pair,
before the extra frame. The pilot printout
shifted single-bit RX by 63 as if left
aligned. Use the right-aligned data in the
retained histories. `03..04` repeat the lost
and working wirings with the diagnostic.
`two-inspect-01..02` independently checked
those two runs, then flipped bits in copies
of the raw input, BUSY during reload, enable,
reset and MISO records. The first MISO edit
at script time 3,118 on port 3 was outside a
transaction and went undetected as expected
for an unused pin observation. A sampled
response edit at 2,621 was rejected by the
CRC. The other four were caught on both
runs. `two-unit-01` checked all addresses
and 4,480 layouts.

Next run `scripts/check-seven.py --board`
on RTL and the verified functional guard-03
netlist. Compare the complete histories on
8, 9, 63 and the miswired 8. Require the
same stimulus on both wirings for 8. Total
841,428 chip edges per backend.

## When the same board works

[Layout](../../Pinwheel/Collective/SingleBusLayout.lean)
uses a Boolean for each transmitting bank
and a Boolean for each receiver's pin order.
Each required arrow fixes a receiving order.
The first four constrain four different
receivers. The last two both constrain 6.
So **there exists an order preserving all
the consumed table samples if and only if
4 and 5 drive the same bank**. This works
even with self-taps on the marker, data and
reader. The two unused order choices are
at 0 and 4. With three labeled A senders,
choose both 4 and 5 and one of five more,
or neither and three of five. That gives
15 partitions, four choices each, 60 of
4,480 boards. This count concerns the lookup
observations. To specialize the *same rule*
as above, also fix A to 0, 1, 2.

For the vote `Layout.coincidence` proves that
*every* order computes the same guard,
including the miswired control. Even at a
contact the two input words can differ.
`Echo.Contact` now requires exactly this
observation. An ordered sample still suffices.
There is no change to the ballot program.

[Evolution](../../Pinwheel/Collective/ReplayEvolution.lean)
gives every causal circuit an execution for
all time and shows that every finite run
agrees with it. [Ballot](../../Pinwheel/Collective/SingleBusBallot.lean)
uses the ordinary delayed sampler and
`Ready.step`, starting with a free state and
one remaining tag or more. It substitutes the
effective faulty contribution **after**
propagation. The first fault observation must
be common at +6. Other fault observations may
depend on both receiver and time. For every
delay matrix in the experiment, every order,
all proposals and any one fault, `decide_iff`
proves the predicate, honest unanimity, the
honest drive window +11 through +14 and the
terminal decisions on every honest chip
from +27 until disturbance. An idle host
continues after START. Sampling uses drive
enables. Actual low levels and spare outputs
are also checked in the digital replay.

[Bridge](../../Pinwheel/Collective/SingleBusBridge.lean)
proves the same taps on the shared layout.
`healthy` relates the repaired lookup result
to the honest ballot. `glitch` relates the late
lookup to the ballot with a fault sinking at
the first sample. Both statements concern
every possible six-bit input. `mixed` shows
that every changed decision leaves both
opinions among the honest voters.
These are equivalences of specified answers
for installed programs. The quad transactions
between them, the miswired timeout and the
particular BUSY and pad histories have separate
digital checks. Local `two-proof-05` and
`two-proof-01a/joint.log`, standard axioms.

### Preserve the incomplete comparison

At `49038781`, `two-pins-01` finished three
connected RTL cases and reached the gate
simulator timeout of 600 seconds after
39,026 complete output rows of 90,153.
The process group stopped. Keep the log in
`two-pins-log-01`. `two-first-01` rechecked
the input hashes and the **first** 30,051
rows only. On x = 8 the testbench, controls,
observations and decoded results match
byte for byte. Public record SHA-256
`416cd11362011e2140da32b34dd09345ed2f242f2104a58fa6acf86c95e8a7ab`.
No result from the second partial case.
The lost-trigger comparison had yet to start.

Retry the four cases at the same limits.
Share only the compiled model. Run one
simulator per session, up to four concurrently
with one common ten-minute deadline for each
backend. Each simulator still contains all
seven connected chips for a full session.

`two-pins-02` at `5a976dba` completed in
566.007 seconds. Four **connected** sessions
per backend, 841,428 chip clocks each on
RTL and guard-03 functional gates. Matching
network testbenches, stimulus, complete
public observations and decoded results.
The results file in either directory has
SHA-256
`80a26319fed3e62e24b7f45fb0f37979179a95c1cc5b4d053b2ff86ce4b0ba57`.
The lost and shared runs at 8 also have the
same stimulus. On 9 and 63 the first four
decisions are all yes. The lost-trigger run
flags both table reads unusable, then makes
the same four ballot decisions as the
working board. No board or analog timing
was measured.

`python3.12 -B scripts/check-seven.py --board --tag NAME`
with fresh NAME and Icarus on PATH repeats the
RTL comparison. Add `--netlist FILE --models DIR`
only with the [verified functional inputs](collective-showcase.md#direct-digital-check).

### Decision

Use the same wired board for both computations.
The lookup supports every six-bit predicate.
When the predicate is known to be two-bank
coincidence, replace that table with the
resident ballot and put a local result at
**every honest device**. Keep the side
condition on the first faulty contact. A
third marker tick is outside the guarantee
for the 28-clock table. The sharper program
handles it. Neither table has a fault contract.

| Portion | Words written | Commands | Active port clocks | Elapsed clocks |
| --- | ---: | ---: | ---: | ---: |
| First table, reset through inspection and RELEASE | 66 | 90 | 22,059 | 12,532 |
| Replace with repaired table, inspect and release | 66 | 90 | 22,059 | 12,595 |
| Replace with ballot, first transfer, two inspections and release | 21 | 56 | 13,762 | 1,966 |
| Each additional ballot with two inspections and release | 0 | 28 | 6,902 | 986 |
| Whole session including three additional ballots | 153 | 320 | 78,586 | 30,051 |

Seven independent quad host ports make these
elapsed times possible. Per port there are
four command and four reply data bits, CS,
serial clock, READY and BUSY. The two voting
nets, common device clock and reset are
separate. All 42 START counts are host inputs.
There are no TX payload bits, only two RX bits
plus the retained status reads. The table
starts all its data pulses after the launch
frames. The vote finishes during the silent
gap of START itself. No host decision between
the two ballot contacts. The **successive
transfers** are a predetermined host script
including reads, releases and reloads. If the
same processor already knows x, a local test
of two masks is simpler. Use this board when
local ownership or replicated decisions matter.

### Reproduce an edited address

```sh
python3.12 -B scripts/demo-programs.py --board 001000 --prove
python3.12 -B scripts/demo-programs.py --board 000000 --prove
```

[The command](../../scripts/collective/demo_board.py) runs the shared
board and the swapped port 5 with the **same host input** for each
address. Read `passed.json` and `Check.lean` together. The two local
checks `review-board-01` and `02` each cover 420,714 public device
clocks on RTL. One edit moves both table selections. Only the plain
answer and the ballot with the one-tick fault change value.

| Input | Plain selection and RX | Repaired selection and RX | Ballots in execution order |
| --- | --- | --- | --- |
| 8 | 9, 1 | 8, 0 | no, yes, no, yes |
| 0 | 1, 0 | 0, 0 | no, no, no, yes |

Here the table stores the actual predicate, so RX 1 means yes.
The swap gives RX 1 twice on **both** addresses. Inspect status at
the table owner before using either result. The ballots are unchanged.

The checker takes the initial images, then reconstructs the two
reloads and all START counts from the schedule. Lean checks the
active program and count at each of the 42 launches, the tap lists
and the missing trigger. It applies the lookup proof on the shared
wiring and specializes `BallotRun.decide_iff`. This admits arbitrary
later fault behavior under its contact assumptions. The continuous
host session, warm installation and actual timeout after the swap
are checked in simulation. The formal result assumes each installed
boundary. [Passive connectivity](collective-review.md#a-wiring-check-before-simulation)
also permits the swap. A legal circuit can be the wrong circuit.
