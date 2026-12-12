# Pinwheel

**An experiment in formal co-design, from mathematical specifications to a routed chip layout.**

Pinwheel is a programmable chip design. Change the program and the same pins
can receive a UART message, exchange data over SPI, read an I²C device or run
a JTAG scan.

Pinwheel uses Lean, a programming language and proof assistant, to specify
protocols, compile programs and describe the circuit that runs them.
What can a proof tell you about how to design a chip?

In one I²C simulation, Pinwheel sent every bit correctly. The other device
acknowledged both the address and the data. Pinwheel reported a fault.
Lean had checked a proof that the compiled program and a reference model of
the write would report the same result for every sequence of input samples.

**The proof was right.** The fix left both the generated hardware description
and the file containing that theorem byte-for-byte unchanged. What changed?

**[Read the interactive essay · Designing a chip and its specification together →](https://attilio-castano.github.io/pinwheel/)**

[![Signal and clock routes in the Pinwheel 8×4 streaming design](docs/explorer/routing.webp)](https://attilio-castano.github.io/pinwheel/#one-clock)

*Pinwheel’s 8×4 streaming design. The signal and clock wires span a
1.72 × 0.71 mm layout. The design passed [ten local Tiny Tapeout prechecks](docs/research/streaming-8x4-jane-street-release-20261114.md#executed-checks).
[Fabrication, timing and power qualification](docs/research/status.md#fabrication-blockers) remain open.*

## From a program to a wire

Send `0x53` over UART at four clocks per bit. **Should the wire be high or low
at clock 12?**

The [specification](Pinwheel/UART/Spec.lean#L18-L25) puts the eight data bits,
least significant first, between a low start bit and a high stop bit.

```lean
def expected (cfg : Config) (byte : BitVec 8) (cycle : Nat) : Bool :=
  (frame byte).getD (cycle / cfg.cycles) true
```

Counting from zero, `12 / 4 = 3` selects the fourth symbol, a zero. The wire
should be low. The final `true` means the wire idles high after the frame.

The [compiler](Pinwheel/Compile/UART.lean#L10-L18) produces ten timed
instructions for Pinwheel’s original engine. Durations are stored minus one,
so `⟨3⟩` means four clocks.

```lean
import Pinwheel.Compile.UART
open Pinwheel

def send : Engine.Program := Compile.UART.program ⟨3⟩ 0x53
```

![UART transmission of 0x53. A low start bit, data bits 1 1 0 0 1 0 1 0 in wire order, and a high stop bit.](docs/explorer/uart.svg)

The first two ones form an [eight-clock pulse](docs/explorer/uart-trace.json)
that ends at clock 12. [Change a bit or its duration →](https://attilio-castano.github.io/pinwheel/#uart)

The [waveform theorem](Pinwheel/Compile/UART.lean#L75-L77) relates the engine
to the specification at **every clock**.

```lean
theorem waveform_correct (cfg : UART.Config) (byte : BitVec 8)
    (incoming : Nat → Bool) (cycle : Nat) :
    (execute cfg byte incoming cycle).levels =
      encodePin (UART.expected cfg byte cycle) := by
  simp [execute, run_simulation, liftState, Pinwheel.UART.waveform_correct]
```

The left side runs the compiled program. The right side encodes the specified
bit as pin levels. Lean proves they agree in this model for all 256 bytes,
all durations from 1 to 256 clocks and every input history.

## What the experiments revealed

Feed the waveform through [two input registers](Pinwheel/Hardware/InputLatency.lean#L23-L30).
At clock 12 the wire is low. The receiving program sees the high from clock 10.
Which instant matters?

| Experiment | Finding |
| --- | --- |
| [Observation](https://attilio-castano.github.io/pinwheel/experiments/observation/) | Two ticks of delay preserve UART bit spacing, limit SPI speed and break the original I²C completion rule. |
| [Equivalence](https://attilio-castano.github.io/pinwheel/experiments/extra-clock/) | Both replacement circuits read `0x96`. One meets the timing limits. Neither matches the original tick for tick. |
| [Architecture](https://attilio-castano.github.io/pinwheel/experiments/architecture/) | To keep a pulse one clock wide, Pinwheel fetches both possible next instructions in one memory read. |
| [Composition](https://attilio-castano.github.io/pinwheel/experiments/composition/) | After switching to SPI, Pinwheel safely retains three I²C instructions but rejects a late command to start the I²C program. |

## Inside the repository

[Compare the two I²C revisions](https://attilio-castano.github.io/pinwheel/evidence/#write),
then follow the [completion rule](Pinwheel/I2C/Controller.lean#L89-L93)
to [instruction 77](Pinwheel/Compile/I2C.lean#L45) and the
[unchanged theorem](Pinwheel/Compile/I2CProofs.lean#L83-L88).

The later [8×4 streaming design](docs/jane-street-8x4-entry.md) holds 64
instructions and has two queues for host data.

- **Circuit** · Follow the [signals and registers in Lean](Pinwheel/Hardware/Circuit.lean#L5-L21)
  through [CIRCT to SystemVerilog](docs/architecture.md#hardware-and-program-paths).
- **Proof** · A [64-byte I²C read](docs/protocols/streaming-ready.md#complete-reads-under-service-and-exact-fault-prefixes)
  completes under stated host and device conditions. [One scenario](PinwheelWitness/I2CRead.lean#L97-L116)
  satisfies them from any initial digital package state.
- **Simulation** · Across [four programs without a reset](docs/research/streaming-8x4-jane-street-behavior-20261115.md#four-programs-on-one-instance),
  the generated RTL and the gate netlist agreed at the public pins on all
  22,323 clock edges.

## Try it locally

Print the programs and build the [offline essay and experiments](docs/explorer/README.md)
with Python 3.12+ and a full Git checkout.

```sh
python3 -B scripts/streaming_8x4_bringup.py fixture
python3 -B scripts/build-explorer.py
```

Open `build/explorer-site/index.html`.

Run the [UART and SPI examples](test/Engine.lean) with the [pinned Lean toolchain](docs/development.md).

```sh
lake build
lake env lean -DwarningAsError=true --run test/Engine.lean
```

The UART trace is in `build/engine/uart-0x53-4cycles.csv`.

[Technical map](docs/README.md) ·
[Physical design](physical/README.md) ·
[Research results](docs/research/results.md) ·
[Journal](docs/research/journal.md) ·
[Validation](docs/validation.md)

## License and contributions

Pinwheel’s original source, documentation and hardware designs are licensed
under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for third-party material and
[CONTRIBUTING.md](CONTRIBUTING.md) for review and testing instructions.
