# Raw input 0 on the frozen 8×4

The worst draft hold path from `ui_in[3]` ends at the first flip-flop that samples protocol input 0. A one-edge ambiguity there has different consequences for UART, SPI, JTAG and I²C. Those four programs were exercised on the [frozen release](streaming-8x4-jane-street-behavior-20261115.md). Other programs can assign their own meaning to the pin.

## Routed path

All nine saved timing coverage logs name `engine.core._2263_/D` as the minimum-delay endpoint from this pin. In the MAX-RC, fast-cell report, falling data passes through `hold11214` (a delay cell), `input6` (a buffer) and `engine.core._5796_._5_` (an AND gate). Arrival is 768.775 ps and required time is 729.920 ps, giving **+38.855 ps** of hold slack. Moving the assumed minimum input delay from 200 to 160 ps gives **−1.145 ps** at the same endpoint. The 161.145 ps break-even value depends on the other draft assumptions. [Timing experiment](streaming-8x4-hold-cap-timing-intake-20261114.md#native-host-hold-sensitivity)

The release Verilog and `digital-02/sampler-binding.json` identify `_2263_` as `r_stage1[0]` and `_2265_` as `r_stage2[0]`. Stage one's Q feeds stage two through a second delay cell, `hold11218`, and the AND gate `engine.core._5797_._5_`. Both are rising-edge flops. On ordinary runtime edges, the [Lean core](../../Pinwheel/Hardware/StreamingReady/Core.lean) loads the raw pin into stage one and the previous stage one into stage two. A guard or capture reading the pre-edge stage two on edge n+2 therefore observes the raw sample from n.

## What if the first sample resolves one edge later?

| Use of input 0 | Consequence and required input behavior |
| --- | --- |
| UART RX | The [frame theorem](../../Pinwheel/Program/StreamingUARTFirstTerminal.lean) counts from the first sampled LOW and requires valid start, data and stop samples at the specified centers. In an ideal constant-baud frame with a bit period of 4Q clocks and Q ≥ 4, moving those centers one clock later still leaves each inside its bit. The decoded byte can survive a late start observation while the public completion edge moves. The replay below isolates this case. |
| SPI MISO and JTAG TDO | The engine uses input 0 sampled two core clocks before the corresponding SPI leading edge or JTAG data clock. If the peer presents the intended bit at both possible raw sample edges, either choice returns that bit. If the bit changes between them, the two choices can return different data. Establish the return-data window for the selected peer, board and programmed clock rate. [SPI contract](../../Pinwheel/Hardware/StreamingReady/SPISession.lean) · [JTAG aperture](../../Pinwheel/Program/StreamingJTAGTrace.lean) |
| I²C SCL | Input 0 senses the resolved clock line. At the standard stretch deadline, release at raw offset 28 reaches the final poll at 30 and can complete the cell. Release at 29 misses that poll and faults. This gives a concrete counterexample to unconditional one-edge tolerance. To promise success with one edge of capture uncertainty, budget an extra edge before the deadline. Input 1 carries SDA and has a separate data requirement. [Bounded-wait replay and proof](../protocols/streaming-ready.md#64-byte-read-proof) |

### Paired UART replay

The control replayed the first 3,619 records of `behavior-02/exact-succession.bin` through the retained `exact.vvp` for the frozen logical netlist. All eight public observation fields matched the archive on every edge, including the host readback of byte `0x96`. The variant held the driven RX bit HIGH for edge 2,713, the first LOW of that Q=4 frame. Every later stimulus record, including the transmitter's bit boundaries and the host's readback commands, was identical.

Only the driven wire and sampled input differed at edge 2,713. BUSY fell at edge **2,869** instead of **2,868**. Every host readback bit matched. This experiment varies one Boolean observation at the pins. Analog settling and the probability of metastability propagation require physical evidence.

To reproduce, use the [edge record format](../../scripts/streaming_wire_cases.py) and the release's `bridge.sv`. Send each record's eight stimulus bytes as decimal fields to `vvp -M "$SUITE/lib/ivl" -m system exact.vvp`, where `SUITE` points to the retained OSS CAD Suite. This loads the system tasks from the relocated installation. In the second run change only `peerLevels` from 0 to 1 at cycle 2,713 with `peerEnabled = 1`. Compare all eight `STREAM_QUAD` fields. The SHA-256 of the 3,619-record control prefix is `5f358c4e2c0c00e58d494c554e6ad32ec3c0b03d8c197d4106e226c3dee2e873`. The compiled model is `c7b1917969a60f9107ff889ad3255fdd45ee05bcfb22348b3848a351e7c2d81a`.

## Design decision

Keep the two-stage layout as the baseline. For a peer whose signal has a guaranteed phase relationship to the core clock, derive the earliest and latest arrivals and slew at the macro pin and rerun extracted timing. For a free-running peer, analyze the crossing into stage one and the resolution time available through the routed stage-one-to-stage-two path. That analysis needs characterized flop data, clock and input transition rates, and a reliability target. Check the protocol's tolerance for the resulting observation uncertainty separately.

A new input delay cell could improve a synchronous hold margin. It cannot impose a phase relationship on an asynchronous peer. The draft port report alone justifies neither a layout edit nor a timing exception. Qualified extraction and the actual integration conditions remain open. [Fabrication decision](status.md#fabrication-blockers)
