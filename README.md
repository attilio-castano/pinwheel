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

## Four experiments

At clock 12 the wire is low. Feed that signal through [two input registers](Pinwheel/Hardware/InputLatency.lean#L23-L30)
and the receiving program still sees the high from clock 10. What can a program
know about the wire? What can the other device tell about the program?

| Experiment | What to try |
| --- | --- |
| [Observation](https://attilio-castano.github.io/pinwheel/experiments/observation/) | Add two ticks of delay. Why does the same change affect UART, SPI and I²C differently? |
| [Equivalence](https://attilio-castano.github.io/pinwheel/experiments/extra-clock/) | Compare the byte, the deadlines and the wires tick by tick. Which circuit would you accept? |
| [Architecture](https://attilio-castano.github.io/pinwheel/experiments/architecture/) | Keep a pulse exactly one tick long. Which instructions have to sit together in memory? |
| [Composition](https://attilio-castano.github.io/pinwheel/experiments/composition/) | Switch from I²C to SPI without a reset. Which parts of the old state can safely stay? |

## How far did it get?

The later **8×4 streaming design** runs up to 64 instructions and exchanges
data with a host through two small queues. The [hardware generator](docs/architecture.md#hardware-and-program-paths)
translates the circuit description in Lean into SystemVerilog through CIRCT.

- **Simulation.** [Four programs ran in succession](docs/research/streaming-8x4-jane-street-behavior-20261115.md#four-programs-on-one-instance)
  without a reset. The generated RTL and the gates used for layout agreed at
  the public pins on all 22,323 edges of that run.
- **Proof.** For a [64-byte I²C read](docs/protocols/streaming-ready.md#complete-reads-under-service-and-exact-fault-prefixes),
  the completion theorem states what the host and device must do. A
  [separate proof](PinwheelWitness/I2CRead.lean#L97-L116) shows one scenario
  satisfying those conditions from any initial digital package state.

## Try it locally

With Python 3.12+ and a full Git checkout, print the streaming example
programs and build the [offline website](docs/explorer/README.md).
Open `build/explorer-site/index.html`.

```sh
python3 -B scripts/streaming_8x4_bringup.py fixture
python3 -B scripts/build-explorer.py
```

With the [pinned Lean toolchain](docs/development.md), run the original UART
and SPI examples. The UART trace lands in `build/engine/uart-0x53-4cycles.csv`.

```sh
lake build
lake env lean -DwarningAsError=true --run test/Engine.lean
```

[Programming guide](docs/jane-street-8x4-entry.md) ·
[Technical map](docs/README.md) ·
[Research results](docs/research/results.md) ·
[Journal](docs/research/journal.md) ·
[Validation](docs/validation.md)

## License and contributions

Pinwheel’s original source, documentation and hardware designs are licensed
under [Apache-2.0](LICENSE). See [NOTICE](NOTICE) for third-party material and
[CONTRIBUTING.md](CONTRIBUTING.md) for review and testing instructions.
