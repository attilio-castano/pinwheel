# One language from a pin to a fabric

This is the integration study for [one review](collective-review.md).
Keep the chip, assembler, independent protocol drivers and release
tests fixed. Ask whether the programs already in use can share
a source language. Use *exact* firmware equality as a control,
including idle pins and otherwise invisible phase splits.

Try the [programming guide](../programmability/flow.md) first.

## Test of the abstraction

Start a local clock at START acceptance. Separate a question on a
fixed raw edge from a question that waits for its first true edge.
After a match the remaining calendar moves with it. A new output
can supply the very next question, even on another chip.

* Reproduce the UART, SPI, I²C, JTAG and HX711 images and the
  transmit-only Ethernet timing example. Compare to the independent
  implementations, including limits, START counts and negative cases.
* Put the same operations underneath the date compiler, the repair
  election and the two-wire vote. Preserve the proofs and adverse
  timings. A pulse used as a shared answer must have a legal wiring
  and satisfy every reader's timing window.
* Give a programmer a way to inspect and change the schedule before
  involving the testbench. Check actual raw edges, output pins and
  retention against the existing digital peers and replay tools.
  Keep assumptions about queue service and external wires explicit.

## Local validation plan

Use fresh names under `build/validation/` in the development checkout
for small host tests and kernel checks. Leave the inventoried
`build/collective/` tree alone. Use independent clean local checkouts
for end-to-end runs. Keep receipts with the [review](collective-review.md).

Bound each new connected example to one million chip clocks per
backend, ten minutes per run and at most four concurrent simulators.
Use one Lean worker for development checks up to ten minutes each.
The [existing proof and hardware regressions](../validation.md)
and earlier [review plan](collective-review.md) retain their own
bounds. Run expensive suites in succession and stop on unexplained
disagreement. No new physical run or external publication is involved.

## What unifies

**Keep the question and its clock together.** In the [programming
guide](../programmability/flow.md), the same local source reads a
sensor, recognizes a mode from a clock, places a claim, or listens
for the first vacancy. [Recipes](../../scripts/collective/protocols.py)
and [the date compiler](../../scripts/collective/flow_date_install.py)
return [ordinary scripts](../../scripts/collective/contacts.py). The
repair and ballot programs use them too. A script has three operations.

* `Hold` spends a fixed interval with known outputs.
* `Wait` moves the origin of subsequent actions to the first matching
  observation plus the sampler delay. A finite budget can end in fault.
* `Every` takes the one runtime count. Each bit can ask a timed
  question, wait for a condition, capture the winning observation,
  or put a queued value on a pin. It can do these together.

This is a practical basis on this ISA. Two unconditional waits can
hold a pattern for four ticks. No sequence of those waits alone can
hold for five. A one-bit guarded stream can wait, but its earliest
raw test is at +2 and it spends the only count. An ordinary wait
can test at +0. Neither a wait nor a hold captures RX data. A long
count need not consume any more program memory than a short one.
There is no claim of uniqueness or minimality across architectures.

Compose local fragments by concatenating their steps, counting
stream uses and adding elapsed times and rows. Add elapsed times
**on the actual path**. A miss shifts everything downstream. So
does a late reservation. Input levels, previous outputs and queue
credits cross the cut. A successful precondition on one path does
not establish the same precondition on all others.

In a [fabric](../../scripts/collective/fabric.py), give several
outputs one conductor name. At pre-edge t, a receiver sees the
conjunction of released levels at the specified earlier or equal
edges. The drives already exist when the inputs are sampled.
[Feedback](../../Pinwheel/Collective/ReplayCircuit.lean) is causal
even with zero wire delay. The named-net compiler rejects undriven
names, oversized unserviced queues and active-high drivers. It
expects ordinary completion at every site. Read the separate
[two-wire contract](collective-two-wires.md#decision) for the
deliberate timeout and the independent faulty contact.

[Dates](collective-dates.md) give times a meaning the next program
can use. [Slots](collective-language.md) describe conditional
holds on a shared line. Neither the nominal date nor the set of
held participants is an extra hardware register. Schedules must
realize them. An answer in a queue will not on its own select a new
program. See the [three levels of reuse](collective-review.md#when-does-one-interaction-drive-the-next).

### Moving an existing question by two clocks

The first `place` helper rejected every positive gap below four.
That was a limitation of the helper. An unconditional wait already
spends exactly two ticks with released outputs. A one-tick or
three-tick gap remains impossible with a fixed prefix of holds and
input-independent waits. A hold costs at least four. On a constant
raw input a successful wait tests true immediately, so any sequence
of successful waits costs an even number of ticks.

Two readers share one wire with a transmitter that sinks on [3,7).
One reads every three ticks starting at +1. The other adds the
[empty wait](../programmability/flow.md#shift-the-clock-without-changing-its-rate).
They return `101` and `001`. Delay the wire by one tick and they now
return `100` and `101`. These are pre-edge observations. The shift
moves the entire train, preserving its rate.

Under `build/validation/collective-clean-03/`, `flow-two-01` reproduced
the old refusal and checked the explicit wait on RTL and in Lean.
`flow-two-02` checked both helpers and the firmware comparison.
`flow-two-03` added these cases to [the connected checks](../../scripts/check-flow.py).
All twelve matched on executable Lean and RTL, 62,983 chip edges,
trace digest `da7f5a72b2284f56b0ce5d8917ef8d258d6aa6a7f552fef799840a9841862846`.
The kernel checked the two hit and sample schedules as part of
the quoted runs.

## One wire and a moving origin

A small [new program](../../examples/spread.py) checks whether
several readings fit in **some** band of width k. A transmitter
knows only its own reading. At the receiver the low interval from
device i is

```text
[sᵢ, sᵢ + W)      sᵢ = origin + P xᵢ + dᵢ
```

Take W positive with P xᵢ ≤ W. Let each delay be between 0 and D
and take P > 2D. Wait on the line for the first low, at r. Sample
once at r + W + P k + D.

* Every pulse has started by then. With any transmitter present
  the wait must succeed by origin + W + D.
* If all readings are within k of one another, no pulse begins
  more than P k + D after the first. At the sample all have ended.
* Otherwise two readings differ by at least k+1. Their beginnings
  differ by at least P(k+1)−D > P k + D. A low survives.

Thus a high sample means **yes**, including equality when k = 0.
The bus has retained the earliest arrival in the listener's phase
and the latest one in the release time. The listener never needs
a numerical estimate of either reading or a transmitter identity.
[Bus.correct and Bus.deadline](../../Pinwheel/Collective/FlowSpread.lean)
work for any index type, assuming the specified pulses. One need
not assume that their union is a single interval.

There is a sharp limit for a listener whose only origin is the
first low. When P ≤ 2D, `collision` constructs an equal and an
unequal pair with the **same entire waveform from that origin**.
No further relative sampling can distinguish them. In the installed
three-sender example the third device repeats the first. For P = 3,
W = 21, D = 2 the observed low ticks are [3,25) for readings 000
with delays 010 and [5,27) for readings 010 with delays 202.
Both runs give RX 1 with no timeout. An absolute clock sees different
onsets. This obstruction applies to that relative encoding.

### Price of the test

The [example](../programmability/flow.md#let-several-devices-answer-at-once)
uses P = 3 and D = 1. The reader must be retained by +52+3k.
One wait can perform up to 26 polls. The guard and the one RX
sample need no host service in between. Four concurrent quad ports
use 12 uploaded words, 26 commands and 6,376 active port clocks.
The cold session through release takes 1,967 clocks, or 7,868 chip
edges. There is one shared signal net besides host, clock and reset.
The three START counts still convey the inputs.

For equality of three-bit readings a conventional alternative is
six successive OR questions, one per value of each binary digit.
Check that exactly one of each pair is present. That takes six
observations and a final reduction, and can take less time. A
host already holding the numbers can simply compare them. The
attraction here is one directly usable bit on the receiver, a
constant number of instructions per site and the absence of a
global choice of band. The pulse duration grows with the **value
range**, exponentially in the number of bits. Fanout and input
loading can invalidate the delay model as sites are added.

## Checks and boundaries

| Check | What it establishes |
| --- | --- |
| [Peripheral corpus](../../test/test_collective_protocols.py) | UART across 250 parameter pairs, SPI across 508, JTAG across 254 half periods, I²C on 27 corners, HX711 on 36 configurations and both SNI transmit recipes. The independent drivers still own framing and peer expectations. |
| [Compatibility](../../test/test_collective_firmware.py) | Same two corpus digests at `080f4f93` and after migration. Compare the full emitted assembler sources, idle and words on 4,139 instances. Also compare 914 images across 18 installations including every request packet, frame time, length, clock ratio and ordered tap. These are instances, with repetition. |
| [Source readback](../../Pinwheel/Collective/FlowReadback.lean) | When `Script.read` succeeds, the program is supported, agrees with the quoted source and re-encodes to every supplied word. Constant holds admit other invisible phase splits with the same duration and minimum number of rows. The Python quotation and the choice of inputs remain reviewable trust boundaries. |
| [Clock interpreter](../../scripts/collective/calendar.py) | Given raw levels and credit times, predict the actual pin changes, successful polls, samples, RX string, terminal outcome and first retained edge directly from source. [Compare](../../scripts/collective/script_pins.py) against measured digital outputs. Derive credit from admitted transactions on serviced traces. This is a test of those runs, with the host protocol checked separately. |
| [Connected instance](../../Pinwheel/Collective/ReplayFlow.lean) | From accepted START with initial high samplers, released idle and no service, the installed programs, counts and passive connections have the certified Ready execution through the deadline. The kernel checks pre-edge inputs, enables, contact markers two ticks before use, retention and queued bits. |
| [Serial comparison](../../scripts/collective/replay.py) | Compare a separate executable Lean model including upload and readout to all connected RTL edges. With the two verified model files and netlist, also require identical gate stimulus, observations and results. Zero-delay functional gates add no board guarantee. |

These checks have distinct scopes. There is no proof of the Python
interpreter, no end-to-end equivalence theorem for every generated
RTL circuit and no physical test of this network.

To recheck compatibility, use the **same new test file** in both
source trees. With `test_file` an absolute path to it, run
`PYTHONPATH=scripts python3.12 -B "$test_file" -v` from each root.
Ordinary test discovery checks the current checkout against the
fixed digests. The old revision is useful for auditing the constants.

### What the recordings caught

At the accepting edge, a newly committed idle value need not yet
be visible. The preceding program's drive survives at +0. The new
idle applies at +1. The first interpreter missed exactly one edge
on the I²C → SPI and SPI → JTAG transitions. Compare
[State.start](../../Pinwheel/Program/StreamingReadyExecution.lean)
with the [regression](../../test/test_collective_timeline.py).
In the four-program recording the revised interpreter matches the
output pads through retention and every returned bit. Queue waits
were 0, 233, 235 and 155 clocks, respectively. In order the first
retained times were +326, +7,337, +834 and +853. The Ethernet replay
also catches the stalls of one through three ticks at bit 64.
[Peer acceptance](ethernet-five.md#refills-and-negative-controls)
can diverge from transmitter success.

Development attempts in `build/validation/collective-clean-02/flow-*`
are separate from the clean verification runs. The following receipts
include the important negative observations.

| Attempts | Observation |
| --- | --- |
| `pre-01`, `vote-01..03`, `cooperate-01..04`, `join-01..05` | Preserved earlier words and plans. Updated a check still reading the old HALT constant and a mock at the former lowering boundary. |
| `peripheral-01..05`, `proof-03..06` | Compared firmware. Resolved a naming collision in the test driver. The kernel accepted the declarations, 16 changed-source rejections and the changed-contact controls. |
| `spread-02..07`, `check-01`, `run-12` | 32,768 combinations of readings, band widths and 0–1 delays against the pulse model. Ten connected sessions including the late answer, feedback, empty and full queues, two inputs and a stretched capture. 51,181 chip edges. An initial kernel check stalled on deciding passivity, resolved by making the finite pair enumeration explicit. |
| `check-02..03`, `run-07..08` | Reused prior observations. The old generated file predates two wiring controls. With those included the 36 date claims match the preceding checker, and repair, lookup and ballot reports agree. |
| `run-01..05`, `run-09..11`, `run-13` | Fixed the warm boundary and the historical SNI report reader. Matched the four-program RTL recording. On each backend matched 64 sensor and listener recordings and 14 completed SNI runs. Changes to a sample, enables, BUSY, a source or the script count were caught. 93 targeted tests passed. |
| `compat-01..05` | Recalculated the migration constants independently from the earlier clean checkout. An earlier tally of 626 omitted 288 images in four joined networks. All 18 comparisons included them. |
| `guide-01..04` | Executed the guide through the first-low sample at +26 and checked the quoted connected run. |

### Checking a serviced program

The [same replay](../../scripts/collective/script_pins.py) now checks
both Speak and the [user's own serial session](../programmability/flow.md#change-protocols-without-a-reset).
In `collective-clean-03/flow-switch-01..03`, a UART quarter-bit time of
five followed by SPI produced 6,608 RTL edges. Running with and without
the optional check gave the same trace,
`89e4f658a6453d27a1a70c4caad9df70440cb07471204ef0e2aca7a61536c9ab`.
`04` rejected a different upload, a missing script and an extra script.
Each kept the raw pins. None produced a checked calendar. `05` checked
the timeline and contact regressions. `07` checked all six guide blocks.

`06` crossed the 32-bit queue boundaries in both directions, including
the first bit after a full two-entry queue. For each of six modes it
loaded 14 programs without a reset. It varied the earlier idle drive,
zero count, last-bit override, open drain, inversion, capture and
unconditional wait. Use the same RTL setup as the guide. No external
peer drives the two pulled-up inputs here.

```python
from collective.flow import Every, Hold, Script, Wait
from collective.bench import device

modes = (
    Every(3, at=1),
    Every(3, at=1, sample=0, drive=("0", "-1"), last=("00", "-10")),
    Every(3, at=1, send=1, drive=("", "1"), last=("00", "110"), invert=True, drain=True),
    Every(3, at=1, sample=1, send=2, drive=("11", ""), last=("110", "010")),
    Every(4, at=2, sample=0, send=0, drive=("0", "0-1"), until="11", within=1, drain=True),
    Every(5, at=2, sample=1, drive=("-1", "0"), until="", within=1),
)
counts = (0, 1, 2, 31, 32, 33, 63, 64, 65, 96, 97, 127, 128, 129)

def program(mode, i):
    before = ((Wait("1", within=2), Hold(4, "-0", change=(2, "0"))), (Wait(""),), ())
    after = ((), (Wait("11", drive="0", within=1),), (Hold(5, "0"),))
    return Script(*before[i], mode, *after[i], idle=("", "1-0", "-00")[i])

for i, mode in enumerate(modes):
    scripts = [program(mode, j % 3) for j in range(len(counts))]
    with device(*scripts) as (host, chip):
        for script, n in zip(scripts, counts, strict=True):
            bits = () if mode.send is None else tuple((7*j+i) % 13 < 6 for j in range(n))
            image = host.load(script.compile())
            transfer = image.submit(bits, bit_count=n).finish()
            assert transfer.release is not None
            assert len(transfer.rx_bits) == (0 if mode.sample is None else n)
```

Expect 31,150, 34,873, 35,611, 38,094, 38,093 and 34,873 chip edges.
Concatenating the six `pins.bin` files in program order gives SHA-256
`8b4e2e8ddec4943132aa9784a8b55fa9d3a3a8063328147be133407b63293286`.
`flow-switch-08` ran the block above from this page and reproduced
that digest. This checks the measured service times. It imposes no
limit on the time a different host may spend servicing the same
transfers.
