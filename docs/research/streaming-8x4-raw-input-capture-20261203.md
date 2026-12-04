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

## SPI and JTAG return-data budget

Let E be the core edge that generates the SPI leading edge or the JTAG data rising edge. The engine uses the raw value from E−2. To allow the incoming transition to be observed one clock late, require the intended bit to be valid for both E−3 and E−2. For each bit count L core periods from its launch reference to E. Use the previous SPI trailing edge or JTAG falling edge that makes this bit available. For the first SPI bit use CS assertion and the peer's select-to-data-valid limit. For the first JTAG bit include entry to Shift-DR and TDO output enable. Credit stalls can lengthen L. A guarantee must cover its minimum.

For a core period T, the latest return to the macro pin plus its effective input setup allowance must fit within **(L−3)T** of the launch reference. The earliest change away from that bit must occur after **(L−2)T plus the input hold allowance**. These are separate max and min checks, including clock uncertainty once at each checked boundary. For nominal E−2 sampling alone the setup window is one T longer. The simulated peer's callback adds one discrete tick in its harness. Use actual propagation times for hardware.

In the four-clock half-period images the ordinary repeating interval is five clocks, including the reservation edge. At the draft 20 ns period, L=5 gives **40 ns** from launch to E−3. The archived port timing gives an effective outgoing clock bound of 4.868 ns (20 − 15.132313 ns on `uio_out[1]`) and a setup allowance of 0.727 ns (20 − 19.272751 ns on `ui_in[3]`). Combining the worst bounds leaves **34.405 ns** from the outgoing macro pin through mux/pad, board, peer clock-to-output, and back through board/pad/mux to the input macro pin. The bit must remain valid there through **60.161 ns** from the same launch reference (E−2 plus the draft 0.161145 ns hold allowance). These illustrative setup and hold budgets assume the retained driver, load, clocks and extraction. Recompute them for the assigned integration, both transition polarities and first-bit enables. A slower programmed protocol clock buys setup time while preserving the two-stage input latency. [Port margin calculation](streaming-8x4-hold-cap-timing-intake-20261114.md#draft-host-timing-margin) · [Engine edge schedule](../protocols/streaming-continuation.md#queues-and-timing)

Independent readback of the frozen release's `behavior-02/legacy/{spi,jtag}/wire.bin` and `rx-expected.bin` gave the following mismatch counts. Each column indexes bit zero of the recorded pre-edge raw inputs relative to the data edge E. Navigation clocks are excluded from JTAG. This comparison resamples the recorded peer waveforms with the circuit and its outputs fixed.

| Frozen case | Data edges | Minimum L | E−4 | E−3 | E−2 |
| --- | ---: | ---: | ---: | ---: | ---: |
| SPI mode 0 | 32,768 | 5 | 16,383 | 0 | 0 |
| JTAG DR scan | 4,097 | 5 | 2,048 | 0 | 0 |

To reproduce, decode the archived wire files with the [public edge format](../../scripts/streaming_wire_cases.py). Select rising SCK with CS asserted for SPI. For the JTAG fixture skip its nine initial rising TCK edges and take the next 4,097. At each offset compare to the expected RX file, MSB first for SPI and LSB first for JTAG. The first SPI bit was already driven before select, so its 1,008-clock select interval does not test a slow first-bit enable. The JTAG first data edge followed its launch by 919 clocks. Neither long interval should be budgeted for a different image or peer. [Peer behavior](../../scripts/streaming_peers.py)

## UART and I²C operating conditions

For UART, let B be the transmitter bit period and let δ be the time from the start transition to the first digital LOW recognized at the raw input, using the same time reference for later bit boundaries. In a constant-baud frame the start check, eight data checks and stop check sample at **δ + (2+4j)QT** for j=0 through 9. Each sample must fall inside its corresponding interval from jB to (j+1)B. Budget the worst start phase, early/late boundary jitter and the receiver's setup/hold guard at those interval edges. For example, Q=4, zero jitter and guards, and an assumed δ between 0 and 2T give the conservative interior **15.4T < B < (152/9)T**. The nominal bit period is 16T. This arithmetic applies the [Lean frame premises](../../Pinwheel/Program/StreamingUARTFirstTerminal.lean) under an explicit delay assumption. Establishing how reliably δ stays within the assumed range is a physical crossing question.

For the standard 31-poll I²C image, the last qualifying raw HIGH is offset 28 from the wait's first sample. Allowing one extra observation clock requires SCL high at the receiver in time for offset **27** and held through the subsequent sample. This gives **6.75 µs at 4 MHz** or **540 ns at 50 MHz** before subtracting electrical guard. Count from the wait's first sample and include the bus pull-up rise to threshold and the return path. These are SCL stretch budgets. Bus frequency, SDA setup and START/STOP timing have separate constraints. [I²C deadline theorem](../../Pinwheel/Program/StreamingI2CClock.lean) · [I²C waveform contract](../../Pinwheel/Program/StreamingI2CWaveform.lean)

## Routed sampler-to-sampler timing

A fresh OpenSTA run isolated the rising-clock path from `engine.core._2263_` to `engine.core._2265_/D` through `hold11218` and the AND gate. It used the archived timing executable, verified netlist, SDC, Liberty and SPEF hashes, and reproduced each case's archived design-wide setup and hold slack. At 20 ns, all nine **draft** cases passed on this path. Each entry below gives hold / setup slack in ns.

| RC model | Fast cells | Typical cells | Slow cells |
| --- | ---: | ---: | ---: |
| MIN | 0.235 / 19.289 | 0.454 / 19.039 | 0.847 / 18.577 |
| TYP | 0.240 / 19.283 | 0.462 / 19.029 | 0.862 / 18.560 |
| MAX | 0.243 / 19.279 | 0.467 / 19.022 | 0.872 / 18.548 |

To reproduce, load each case in `timing-coverage-01/request.json` using the [coverage runner's timing setup](../../scripts/streaming_8x4_hold_cap_timing_coverage.py). Run `report_checks -from [get_pins engine.core._2263_/CLK] -to [get_pins engine.core._2265_/D] -path_delay max -format full_clock_expanded` and repeat with `min` in that case's corner. Worst interstage setup slack was **18.547918 ns**, and worst hold slack was **0.234823 ns**. The +38.855 ps input hold result concerns a different path ending at stage one.

The interstage setup slack measures how much later an ordinary digital transition could arrive in the draft timer. To estimate a synchronizer failure rate, use the cell provider's metastability model and its convention for available settling time, qualified interstage delays and clock skew, core frequency, asynchronous transition rate and the system reliability target. Until then the timing supports retaining the existing sampler as the reference. A peer-specific SPI/JTAG budget miss can first be tested with a longer programmed half-period.
