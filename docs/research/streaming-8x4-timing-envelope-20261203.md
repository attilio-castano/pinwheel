# Timing envelope for the frozen 8×4

Use the existing sampler and frozen GDS `d4cd48f0…` as the reference. The local evidence identifies which clock the host and each protocol must satisfy. The numerical physical allowances use the archived draft extraction and constraints. The 4 MHz and 50 MHz profiles are study points.

## SPI and JTAG

Let E be the core edge that updates SCK or TCK to its active level. In the Lean window, input index L+1 generates the leading edge and reads the second sampler holding input index L−1. The resulting pin state occupies trace index L+2 because the trace starts with the initial state. The Icarus bridge reports the raw input before E and the new output after E in the same record. The peer callback sees the latter and sets the drive for E+1. Therefore the hardware consumes the raw sample at **E−2**. [Lean window](../../Pinwheel/Program/StreamingCellWaveform.lean) · [Sampler path](streaming-8x4-raw-input-capture-20261203.md#routed-path)

In paired frozen-netlist runs, opposite values were driven at E−3 and E−2 for one return bit. Reversing those two values reversed the reported bit. This held for SPI modes 0 and 2 and for JTAG with programmed half-periods of 3 and 4 clocks. Every other return bit matched the control. With a peer that applies its clock-to-output delay in the post-edge callback, the last passing callback delays were 1 and 2 clocks, respectively. Adding one clock to either delay corrupted 9 of 16 returned bits in all three programs. A one-clock longer half-period restored the complete reply at callback delay 2.

The shortest ordinary return interval is half-period + 1 core clocks. Reserving one observation clock means the intended bit must already be valid at E−3 and remain valid through E−2. For the first bit, subtract three core periods from the interval between CS assertion or the JTAG edge that makes TDO available and the first data clock. Include the peer's output-enable time where applicable. The observed first intervals were 249–250 clocks for SPI and 161–178 for JTAG with this host schedule. The SPI fixture already drove bit zero before select. A peer with a slow first-bit enable needs its own bound and replay at the intended host schedule.

| Study point | Program setting | Bit-clock ceiling | Time from previous trailing edge to E−3 |
| --- | ---: | ---: | ---: |
| 4 MHz | 4 core clocks | 444.444 kHz | 500 ns before physical guard |
| 50 MHz | 3 core clocks | 7.143 MHz | 20 ns before physical guard |
| 50 MHz | 4 core clocks | 5.556 MHz | 40 ns before physical guard |

At 50 MHz the draft port allowances consume 5.595 ns of those intervals. This leaves **14.405 ns** at half-period 3 or **34.405 ns** at half-period 4 for the path from outgoing macro pin through mux, pad, board, peer and back to the incoming macro pin. Under the same assumptions the bit must remain valid at the macro pin through 40.161 ns or 60.161 ns, respectively, from the trailing core edge. To use a real peer, insert its worst clock-to-output and first-bit enable limits and bound board and shuttle delays, return slew and earliest invalidation. [Draft port allowances](streaming-8x4-raw-input-capture-20261203.md#spi-and-jtag-return-data-budget)

## UART and I²C

UART at 4 MHz and 115200 or 9600 baud, and at 50 MHz and 115200 baud, returned `0x55` at the board guide's Q values of 9, 104 and 109. Trials used start phases of 0, 1/16 and 15/16 core periods. The off-edge trials delayed the first LOW observation by one extra clock. Completion remained 38Q+3 edges after the first LOW. With an alternating byte and a fixed phase, moving the boundary between the final data bit and stop just across the sample changed the reply to `0xD5` with no framing fault. For constant bit time B, core period T and first-low delay δ in [0,2T), a conservative zero-jitter window requires δ + (2+4j)QT in each bit j=0 through 9. The interior bound is **(38Q+2)T/10 < B < 38QT/9** for these Q values. An actual UART profile must budget boundary jitter, input settling and start-detection uncertainty. [UART timing proof](../../Pinwheel/Program/StreamingUARTClock.lean) · [Board study points](../board-clock-guide.md)

The I²C deadline is counted from the first sample of the wait. With a 31-poll budget, raw SCL HIGH at offsets 27 and 28 passes the data-slot boundary and 29 faults. With a 255-poll budget, those offsets are 251, 252 and 253. The three 4 MHz profiles returned all 585 bits for the two passing offsets. At the long 50 MHz setting both passing trials advanced past the stretched slot and matched the first 13 bus bits before cancellation. In all late trials the host retained exactly the 11 bits preceding the missed slot.

To budget one extra observation clock, require resolved SCL HIGH by offset 27 for the standard profile or 251 for the longer profile. That is **6.75 µs** or **62.75 µs** at 4 MHz and **5.02 µs** for the long profile at 50 MHz. Subtract margin for the receiver aperture. Include pull-up rise to threshold and the return path before the raw sample. Require resolved SDA to equal the intended data at the raw aperture used by the resulting capture, including either plausible aperture if SCL can be recognized on adjacent clocks. Use the board guide's separate waveform requirements when selecting LOW and HIGH durations. [Deadline proof](../../Pinwheel/Program/StreamingI2CClock.lean) · [Waveform proof](../../Pinwheel/Program/StreamingI2CWaveform.lean)

## Host upload and internal hold

The frontend latches all four MOSI lanes when CS is active and the previously sampled SCK is LOW while the current SCK is HIGH. The host must first open the frame with SCK LOW. Each sampled LOW resets the edge detector for the next nibble. The Python transport presents the next nibble during its low phase, with one core edge of LOW per nibble by default. Both one- and two-clock phases uploaded and committed an image. A deliberate one-edge flip on MOSI lane 1 during the first sampled HIGH of a WRITE nibble rejected the frame. The adjacent-edge flips were accepted, including on the second sampled HIGH with two-clock phases. A clean retry of the same request succeeded. Keep the four data lanes stable together across the first recognized HIGH, including their individual physical setup and hold apertures. [Frontend capture equation](../../Pinwheel/Hardware/Streaming/Frontend.lean) · [Host transport](../../scripts/streaming_transport.py)

The retained 20 ns port reports give break-even draft latest arrivals of 14.053 and 14.051 ns for CS and SCK, relative to the reference launch edge. The four MOSI lanes range from 14.595 to 17.306 ns, with lane 3 limiting latest arrival and lane 1 limiting earliest change at 0.154 ns relative to the same-edge hold reference. These are one-variable bounds with the draft drive, skew, load and extraction. Translate host phase and per-lane skew into actual min/max arrival and slew constraints before applying them together.

The shortest internal path in the MAX-RC fast-cell case is `engine.frontend._1306_/Q` (reply logical bit 91) to `engine.frontend._0938_/D` (last reply bit 107). Reopening the retained extracted case produced the following hold slack. The published nine-case baseline and these perturbations both are draft timing.

| OpenSTA case | Internal reply hold | MOSI lane 1 hold |
| --- | ---: | ---: |
| 200 ps minimum input delay, 200 ps hold uncertainty | +31.572 ps | +45.780 ps |
| MOSI arrives 40 ps earlier | +31.572 ps | +5.780 ps |
| Hold uncertainty increases by 40 ps | −8.428 ps | +5.780 ps |

The same values reproduced at 20 and 250 ns. Reducing the core clock rate provides extra setup time and leaves the same-edge hold deficit under increased uncertainty. The two sampler stages had 18.548 ns of worst draft setup slack at 20 ns. The retained Liberty files supply ordinary timing tables. A quantitative synchronizer failure rate needs applicable metastability characterization, input transition rates and a deployment reliability target. [Interstage timing](streaming-8x4-raw-input-capture-20261203.md#routed-sampler-to-sampler-timing)

## Decision and reproduction

Carry the frozen candidate forward. The longer programmed SPI/JTAG half-period recovered all bits at the tested peer-delay boundary. The I²C stretch budget can likewise be selected in the program. The observed internal hold sensitivity calls for a shuttle clock uncertainty bound. A demonstrated required synchronous failure under qualified constraints would identify the target for a physical repair.

Use the [boundary driver](../../scripts/streaming_8x4_timing_boundaries.py) to build a local simulator from the unpacked release overlay and the pinned vendor Verilog described in the [release replay](streaming-8x4-jane-street-behavior-20261115.md#run-from-a-release-checkout). The driver verifies the frozen GDS, gate netlist and vendor files and records the compilation in `model.json`.

```sh
python3 -B scripts/streaming_8x4_timing_boundaries.py "$VVP" host \
  --release "$PINWHEEL_RELEASE" --models "$PINWHEEL_MODELS" \
  --iverilog "$IVERILOG" --out build/timing-boundary-host
```

Repeat with `serial`, `uart`, and `i2c`, using a fresh output directory for each. The archived replay accepts `"$VVP" "$ARCHIVED_EXACT_VVP" host`; for a relocated archived model, the VVP wrapper can load system tasks with `-M "$SUITE/lib/ivl" -m system`.

For static replay, start from the [draft timing intake](streaming-8x4-hold-cap-timing-intake-20261114.md#native-host-hold-sensitivity). In the MAX-RC fast-cell case read the min paths from the internal launch flop's CLK to the capture flop's D and from `ui_in[5]`. Perturb the port's minimum input delay or the clock's hold uncertainty independently. Repeat with a 250 ns period.

Timing signoff still needs accepted five-layer extraction and Liberty pairings from IHP or an accepted provider, and TTIHP27a's clock and I/O budget from Tiny Tapeout. The public five-layer extraction change is still draft and the public shuttle staging repository supplied no parent timing data during this check. A specific board and peer can be evaluated against the bounds above. [IHP extraction change](https://github.com/IHP-GmbH/IHP-Open-PDK/pull/1237) · [TTIHP27a staging](https://github.com/TinyTapeout/tinytapeout-ihp-27a-staging)
