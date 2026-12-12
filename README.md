# Pinwheel

**A programmable chip design for speaking different protocols on the same pins.**

A Pinwheel program says which pins to drive, how long to hold them and when to
listen. Load a different program and the same circuit can receive UART, exchange
data over SPI, read an I²C device or run a JTAG scan.

Pinwheel uses [Lean](docs/architecture.md#three-connected-layers) to specify
what another device should see on the wires, describe the circuit and prove
properties of its digital behavior. The design and the specification evolved
together. A one-clock pulse dictated [how to lay out instructions in memory](docs/storage/compact-execution-study.md#full-capacity-follow-up).
In the other direction, two input registers changed [what it means to finish
an I²C write](docs/input-latency.md#the-revision).

**[Read the illustrated essay](https://attilio-castano.github.io/pinwheel/)** ·
[Four experiments](https://attilio-castano.github.io/pinwheel/experiments/) ·
[Technical evidence](https://attilio-castano.github.io/pinwheel/evidence/)

[![Signal and clock routes in the Pinwheel 8×4 streaming design](docs/explorer/routing.webp)](https://attilio-castano.github.io/pinwheel/#one-clock)

## From a program to a wire

This Lean program sends `0x53` over UART on the original Pinwheel machine
model. Each bit lasts four clocks. The duration field stores that count minus one.

```lean
import Pinwheel.Compile.UART
open Pinwheel

def send : Engine.Program := Compile.UART.program ⟨3⟩ 0x53
```

![UART transmission of 0x53. A low start bit, data bits 1 1 0 0 1 0 1 0 in wire order, and a high stop bit.](docs/explorer/uart.svg)

The first two data bits are both ones. In the [recording](docs/explorer/uart-trace.json)
they form one high pulse lasting eight clocks. [Change a bit or its duration](https://attilio-castano.github.io/pinwheel/#uart)
and follow the wire one clock at a time.

The [waveform theorem](Pinwheel/Compile/UART.lean#L75-L77) says the compiled
program matches the [independent specification](Pinwheel/UART/Spec.lean#L18-L25)
at every clock, for all 256 bytes and all durations from 1 to 256 clocks.

## Four experiments

At clock 12 the wire is low. Feed that signal through Pinwheel’s two input
registers and the receiving program still sees high. Both answers are right.
Which one matters?

| Experiment | What to try |
| --- | --- |
| [Observation](https://attilio-castano.github.io/pinwheel/experiments/observation/) | Add two ticks of delay. Why does the same change affect UART, SPI and I²C differently? |
| [Equivalence](https://attilio-castano.github.io/pinwheel/experiments/extra-clock/) | Move a sample by one clock. Can a circuit return the right byte and still miss a deadline? |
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
- **Layout.** The routed design passed all ten local Tiny Tapeout prechecks.
  [Fabrication, timing and power](docs/research/status.md#fabrication-blockers)
  remain open. Pinwheel has yet to be tested in silicon.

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
