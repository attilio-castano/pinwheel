# Pinwheel Streaming

Pinwheel runs one pin program at a time. A host uploads instructions
that set levels, wait for inputs and move bits at programmed intervals.
One instance can receive UART, then read an I²C target, exchange SPI data
and scan JTAG. The host chooses the transfer and supplies the data.
The chip handles each timed edge, including waits for the other device.

**What happens when the next device needs a protocol I never planned for?**

After freezing the first 8×4 layout, I tried to read an HX711 load-cell converter with it.
One four-word program read the right 24-bit value and silently selected the wrong gain for the next reading.
One extra rising edge was enough. Fixing it took a change to the uploaded program.
The four [SystemVerilog files](../src/) and the gates stayed the same.

Pinwheel is my entry for [Jane Street’s protocol emulator ASIC competition](https://blog.janestreet.com/protocol-emulator-asic-competition/).
The experiment below runs entirely in digital simulation.

[Edit a program](#change-a-running-program) · [Architecture](#the-architecture) ·
[Sensor waveform](#a-protocol-added-after-layout) · [Verification](#verification) ·
[Physical build](research/streaming-8x4-guard-release-20261228.md#physical-build)

## Change a running program

From the repository root, use Python 3.12+ with `iverilog` and `vvp` on
your path. No PDK or Lean installation is needed.

```sh
python3 -B scripts/demo-entry.py --try-hx711 A64 --low-ticks 7
```

Predict the second read before looking at the output. The simulated
converter sees only clock edges. A read of the **current** sample also
selects the **next** channel and gain. The host loads an identical
follow-up program after each selection. The simulated inputs carry
distinct test values so the second read reveals which one was selected.

| First program | Words | Ticks low after each data bit | Rising edges | First sample | Next label |
| --- | ---: | ---: | ---: | ---: | ---: |
| Baseline A ×128 | 4 | 4 | 25 | −123456 | +128 |
| Edited A ×64 | 6 | 7 | 27 | −123456 | +64 |

Try `--try-hx711 B32 --low-ticks 4`. Expect 26 rises and −32.
Keep `B32` and change only the duration. The clock spacing changes
while the channel stays put. The demo compiles the RTL once and loads
both pairs of programs through the host pins on one instance. It prints
the hex instructions and saves every measured pulse width in
`experiment.json` under the printed directory.

To change the instructions themselves, edit
[`hx711_image`](../scripts/streaming_ready_hx711.py). Start with the
`stream` cell. Its first phase drives the pin high, so the second
phase's `high_cycles` field sets the physical **low** duration.
[`lower`](../scripts/streaming_ready_compile.py) assembles the image.
[`read_sample`](../scripts/streaming_ready_hx711.py) calls
`host.load(image)` and `loaded.submit(bit_count=24)` through
[`ReadyHost`](../scripts/streaming_ready_transport.py). Repeating the
command builds and loads the edited words. The peer still checks the
pulse count independently. For a different device, replace its peer
and expectations as well as the instruction sequence.

## Try the examples

The first command runs the public checks with the Python standard
library alone. The second runs the fixed RTL regression with Icarus.

```sh
python3 -B scripts/check-submission.py --portable
python3 -B scripts/demo-entry.py --sensor
```

The [demo](../scripts/demo-entry.py) compiles the four RTL files, clocks the
public host interface and checks the replies against simulated devices.
It prints its output directory, including the binary pin trace and a
`report.json` with the exact instruction words. One cold reset starts the
following sequence. The same simulator instance stays alive for all four uploads.

| Upload | Program words | What the device does | Last core edge |
| --- | ---: | --- | ---: |
| UART | 9 | Receives `0x96` with [16 clocks per bit](../scripts/streaming_uart_compile.py) | 3,619 |
| I²C | 7 | Reads 64 bytes from address `0x52` while the target stretches SCL | 13,972 |
| SPI | 4 | Exchanges 64 bits in both directions | 16,921 |
| JTAG | 13 | Scans 65 bits, crossing a word boundary | 22,323 |

Each program has to release its result before its successor can take over.
The trace includes host traffic, waits and handoffs. The sensor experiment
runs separately on the same compiled circuit.

## The architecture

```text
Host actions            Inside the 8×4                         Peer
                        ┌───────────────────────────────┐
upload program ────────►│ 64 × 64-bit instruction store │
                        │                │              │
start with bit count ──►│                ▼              │
refill TX ─────────────►│ 2 × 32 TX ──► engine ─────────┼─► 3 pin drivers
drain RX ◄──────────────┤ 2 × 32 RX ◄──        ◄────────┼── 2 sampled inputs
                        └───────────────────────────────┘
```

Pinwheel has two sampled inputs, three outputs with individual enables, and
64 instruction slots of 64 bits each. A four-bit host link loads a program,
starts a transfer and keeps two 32-bit words of transmit and receive data
queued in each direction. The program describes **when to act**. The host
supplies the payload and bit count. Long transfers can outlive both queues
if the host services them in time.

The engine holds the result until the host acknowledges and releases
it. This prevents a late read of the previous transfer from becoming
the first word of a new one. Power loss or deselection requires another
reset and upload. The [bring-up sequence](info.md#how-to-test)
includes the first request and the expected response.

A `pulse` holds two programmed output patterns for specified cycle counts.
A `stream` repeats a cell for the requested bit count and can transmit,
receive or do both. A sampled guard can postpone capture and the start of
the second phase until a peer is ready. A `drive_wait` holds a pin pattern
while testing inputs without consuming a stream bit. `halt` and `fault`
leave a result for the host to inspect. A bounded wait faults on the last
unsuccessful poll, preserving the prefix already received.

The [assembler](../scripts/streaming_ready_compile.py) accepts one
`stream` instruction between a fixed prefix and suffix of pulses and
waits, then a terminal instruction. The host chooses the repetition
count at `START`. There is no general branch or second concurrent engine.
That trade keeps timing local to the chip while the host makes decisions
between transfers.

For example, a [seven-word I²C program](../scripts/streaming_ready_compile.py)
covers both a 64-byte read and a 64-byte write. The host supplies a
585-slot plan for the address, data and acknowledgments. The program
releases SCL, then waits until the sampled line actually rises. Clock
stretching adds time without adding a bit. The host examines acknowledgment
bits afterward. This particular program cannot branch on a NACK mid-transfer.

[Instruction encoding](protocols/streaming-ready.md#instruction-representation) ·
[Host wire format](protocols/streaming-continuation.md#quad-host-wire-format) ·
[Host API](../scripts/streaming_ready_transport.py) ·
[Pinout and first transaction](info.md) ·
[Example program generator](../scripts/streaming_8x4_bringup.py)

## A protocol added after layout

An [HX711](https://cdn.sparkfun.com/datasheets/Sensors/ForceFlex/hx711_english.pdf#page=5)
presents a signed, MSB-first conversion. DOUT goes low when the value is
ready. The first 24 PD_SCK pulses shift out data. **The total number of
rising edges selects the next conversion.** See the AVIA datasheet,
Figure 2 and Table 3.

| Next channel and gain | Total rising edges | Words in the program |
| --- | ---: | ---: |
| A ×128 | 25 | 4 |
| B ×32 | 26 | 5 |
| A ×64 | 27 | 6 |

Here is the complete A ×128 program, with `START` set to 24 bits and a low
idle clock. The [assembler and device model](../scripts/streaming_ready_hx711.py)
generate and test all three programs.

| Word in hex | Operation | What happens at the pins |
| --- | --- | --- |
| `0004000000400004` | `drive_wait` | Keep PD_SCK low while DOUT is high. |
| `0000000810481821` | `stream` | Drive high, sample the delayed input, drive low. Repeat for 24 bits. |
| `0314000000480004` | `drive_wait` | Hold the 25th high until DOUT returns high, with a 12-poll limit. |
| `0000000000000002` | `halt` | Return PD_SCK low and retain the result. |

I inverted the usual clock polarity so the sensor advances at the beginning
of a cell. That puts the captured sample inside the high phase. It also
means that returning to the first phase after a cell **already raises
PD_SCK**. An ordinary extra pulse followed by a return to that phase sent
26 clocks. The corrected program uses that return edge as clock 25. One or
two additional pulse words before the final wait select B ×32 or A ×64.

The peer counts edges on protocol output 0 (`uio[0]`) and drives input 0
(`ui[3]`). It has no access to the program. With a 4 MHz model clock, a tick
is 250 ns. The peer updates data a tick after each rise. The observed high
intervals are 0.75–2 µs and the intervening lows are 1 µs. A real hookup
needs a defined low clock while the pin is released, compatible voltages
and a checked timing budget.

I ran the same sample twice, changing only word 3. Both programs returned
−123456 and matched on the first 24 clocks. The upper trace shows a
250 ns pulse that selects the wrong channel. The lower trace ends with
the intended 25th pulse. The demo generates this plot from the high and
low intervals observed by the sensor model.

![Simulated PD_SCK. A pulse instruction generates 26 rising edges and selects B at gain 32. A wait ends the frame at 25 and selects A at gain 128.](images/hx711-gain.svg)

I then left the same peer connected while reloading the **same second
program** in both experiments. The peer watches PD_SCK through the
reload. It chooses a distinct test value for each input using only the
preceding edge count. This makes the error visible in data returned to
the host one transaction later.

| Third word on first read | First result | Edges | Selected input | Second result |
| --- | ---: | ---: | --- | ---: |
| Pulse | −123456 | 26 | B ×32 | −32 |
| Wait | −123456 | 25 | A ×128 | +128 |

The second values are labels I assigned to the inputs. The peer waits
4,096 clocks after the last falling edge to present the next label.
This short delay tests the digital handoff. It does not predict the
analog output or the time it takes a real converter to settle.

The tests also cover both signed limits and an already-ready zero.
The normal program can wait indefinitely for DOUT. A variant with a
32-poll limit in the **chip** retains an empty fault and emits no
clock when the sensor is absent.

### What if the host stops polling?

The distinction between a chip timeout and a host timeout matters here.
At 80 samples per second, one conversion period is 12.5 ms, or 50,000
core clocks in this example. I made the simulated peer wait that long.
After 32 **host** exchanges the host gave up polling at clock 8,117.
The chip was still waiting. I left the host bus idle for the next
50,000 clocks, with the chip enabled and clocked.

| Core clock measured from the start of the request | What happened |
| ---: | --- |
| 50,000 | The peer lowered DOUT. |
| 50,004 | Pinwheel raised PD_SCK for the first time. |
| 50,247 | The 25th pulse ended. |
| 58,117 | The host resumed polling. It retrieved −144745 from the original transfer. |

There was just one `START`. A 24-bit reading fits in one receive slot,
so the host could leave for the entire read. A longer transfer can fill
both slots and needs service. The test uses a fixed readiness delay.
It does not model analog settling after power-up or a gain change.

## Verification

I wrote the engine and instruction semantics in Lean. The proofs cover
properties including queue bounds, captured-bit order and what survives
a timeout. Completion depends on explicit host-service and peer assumptions.
A circuit emitter produces MLIR, and CIRCT lowers it to SystemVerilog.
The release check regenerates all four files and compares every byte.
The [proof boundary](protocols/streaming-ready.md#verification-boundaries)
and [implemented-netlist checks](research/streaming-8x4-hold-cap-digital-precheck-20261107.md)
describe the separate links between models, register equations and gates.

* The [direct equivalence check](../scripts/submission_equivalence.py)
  pairs each RTL register bit with one flip-flop in the release netlist.
  Yosys exposes the register boundaries. ABC compares the 6,039 next-state
  bits, 24 public output bits and every clock and reset pin for arbitrary
  binary state and inputs. Four deliberate inversions test the comparator.
* How do the states come to match? Yosys checks each design independently
  from arbitrary binary contents. On a rising edge with `rst_n` or `ena`
  low, the current instruction becomes HALT, the four empty queue slots
  each default to 32 valid bits, and the frontend samples CSn and SCK.
  All other register bits clear. The public outputs are zero while
  inactive. Both designs reject the deliberately wrong all-zero defaults.
  Together the checks give an induction over clock edges with common
  inputs, Boolean cell functions and ideal clocking.
* Functional gate simulation passed 35 public-pin cases. A deliberate
  sampler wiring change moved the UART result one clock early, which the
  independent check caught.
* In the four-upload demo, RTL and gates agreed on every recorded
  observation across 22,323 core edges. Both also passed the HX711
  peer and controls. The HX711 result is a simulation experiment.
* I also tried the [Tiny Tapeout selector](research/streaming-8x4-guard-release-20261228.md#placement-and-host-timing)
  with real controller and multiplexer netlists in a local placement.
  I made every other design drive unknown values and swept all 1,024
  addresses. Only one enabled Pinwheel. After selecting it, the four
  uploads still matched the complete public trace. This is a digital
  test of the selector, with no assigned shuttle address.
* Timing at the pins matters. For an SPI or JTAG active edge E, the
  engine uses the raw value from E−2. The conservative peer contract
  asks for stability from E−3 through E−2. See the
  [guard-03 peer timing budget](research/streaming-8x4-guard-release-20261228.md#placement-and-host-timing)
  and [board clock guide](board-clock-guide.md).

I used AI tools to develop code and proof attempts, review assumptions,
build test peers, investigate routing and timing, and prepare the release
checks and this write-up. The Lean kernel, simulations, negative controls
and physical reports are the evidence for the corresponding claims.

## Layout and limits

The Tiny Tapeout top is `tt_um_pinwheel_streaming_ready_d2`.
The four RTL files are the same in both layouts. I also ran the
[standard template](research/streaming-8x4-submission-20261226.md#stock-routing)
locally from those files. It was still routing at the 6½-hour stop.
I built guard-03 from a separate routed layout and checked the exact GDS
locally. The [entry status](competition.md#entry-status) tracks the
planned Tiny Tapeout custom-GDS run, hosted precheck and submission.

Why change a layout that already passed local precheck? With the current
tools and provisional wiring models, the November version missed the
stock hold requirement at 4,293 endpoints. Its worst path was 56.632 ps
short. Stretching the clock period cannot fix a race at the same edge.

I used [Lean to compare candidate delays](research/streaming-8x4-lean-timing-20261227.md),
placed buffers near receiving registers and adjusted short input and
return paths. A delay helps hold and consumes setup time. The early
plans also changed other routes. I repeated placement checks, routing,
extraction, timing and logical comparison on the resulting design.
On **guard-03**, the worst stock hold slack is **+27.178 ps** and setup is
**+209.649 ps** across nine combinations of wiring and device corners
at 20 ns. The clock and exceptions stayed fixed. Lean checks the
implications of the supplied timing data. The accuracy of those data
depends on the physical models.

The [candidate checks](research/streaming-8x4-guard-release-20261228.md)
match the proof netlist against the schematic across 100,853 instances.
The transistor comparison matched 40 circuit pairs with strict port
checking. All 23 antenna categories cleared. Reusing space changed
the power grid loads and some reset connections, so I replayed two
workloads for power and tested the heaviest shared reset networks
with transistor models.

The 50 MHz target remains unqualified. A stronger test that independently
varies wire delays at 6% still fails. The actual parent clock, data and
reset arrivals, pad loads, power ramp and supply impedance remain open.
[The metadata](../info.yaml) leaves the operating frequency unspecified
(`clock_hz: 0`). The experimental Ethernet SNI transmitter needs 60 MHz
and is outside the demonstrated set.

[Local rehearsal and release procedure](submission.md) ·
[Fabrication decision](research/status.md#fabrication-blockers) ·
[Apache 2.0 license](../LICENSE) · [Notices](../NOTICE)
