# Pinwheel

**Can a programmable chip make the same timing guarantees as a circuit built for one job?**

In Pinwheel, “hold this pin high for four clocks” is one instruction.
Change the program and the same pins can speak UART, SPI, I²C or JTAG.
The protocol rules, compiler and chip design are all written in Lean,
a programming language and proof assistant.

In one I²C simulation, Pinwheel sent every bit correctly and received both
acknowledgments. It reported a fault. Lean had proved that the compiled
program and the reference model agreed on the result for every input history.

**The proof was right.** The fix left the generated hardware description
and the file containing the theorem byte-for-byte unchanged. What changed?

**[Read the interactive essay · Designing a chip and its specification together →](https://attilio-castano.github.io/pinwheel/)**

[![Signal and clock routes in the Pinwheel 8×4 streaming design](docs/explorer/routing.webp)](https://attilio-castano.github.io/pinwheel/#one-clock)

*The 1.72 × 0.71 mm layout of Pinwheel’s later streaming design passed
[ten local Tiny Tapeout prechecks](docs/research/streaming-8x4-jane-street-release-20261114.md#executed-checks).
[Fabrication, timing and power qualification](docs/research/status.md#fabrication-blockers) remain open.*

## From a program to a wire

Send `0x53` over UART at four clocks per bit. **What happens at clock 12?**

The [specification](Pinwheel/UART/Spec.lean#L18-L25) puts the eight data bits,
least significant first, between a low start bit and a high stop bit.

```lean
def expected (cfg : Config) (byte : BitVec 8) (cycle : Nat) : Bool :=
  (frame byte).getD (cycle / cfg.cycles) true
```

Counting from zero, `12 / 4 = 3` selects the fourth symbol, a zero.
The wire should be low. After the frame it idles high (`true`).

For each symbol the [compiler](Pinwheel/Compile/UART.lean#L10-L18) tells the
original engine which level to hold and for how long. It stores the duration
minus one, so `⟨3⟩` means four clocks.

```lean
import Pinwheel.Compile.UART
open Pinwheel

def send : Engine.Program := Compile.UART.program ⟨3⟩ 0x53
```

![UART transmission of 0x53. A low start bit, data bits 1 1 0 0 1 0 1 0 in wire order, and a high stop bit.](docs/explorer/uart.svg)

The first two ones form an [eight-clock pulse](docs/explorer/uart-trace.json)
that ends at clock 12. [Change a bit or its duration →](https://attilio-castano.github.io/pinwheel/#uart)

In the [waveform theorem](Pinwheel/Compile/UART.lean#L75-L77), the left side
runs the program and the right side looks up the specified bit.

```lean
theorem waveform_correct (cfg : UART.Config) (byte : BitVec 8)
    (incoming : Nat → Bool) (cycle : Nat) :
    (execute cfg byte incoming cycle).levels =
      encodePin (UART.expected cfg byte cycle) := by
  simp [execute, run_simulation, liftState, Pinwheel.UART.waveform_correct]
```

In this model the pin levels agree **at every clock**, for all 256 bytes,
all durations from 1 to 256 clocks and every input history.

## What the experiments revealed

At clock 12 the wire is low. Behind [two input registers](Pinwheel/Hardware/InputLatency.lean#L23-L30),
the receiver still sees the high from clock 10.
[What if the program has to decide whether a wire is free right now?](https://attilio-castano.github.io/pinwheel/#stop)

| Experiment | Finding |
| --- | --- |
| [Observation](https://attilio-castano.github.io/pinwheel/experiments/observation/) | Two ticks of delay preserve UART bit spacing, limit SPI speed and break the original I²C completion rule. |
| [Equivalence](https://attilio-castano.github.io/pinwheel/experiments/extra-clock/) | Two replacement circuits read the right byte, `0x96`. Only one meets the timing limits. Neither matches the original tick for tick. |
| [Architecture](https://attilio-castano.github.io/pinwheel/experiments/architecture/) | To end a pulse on time, the machine fetches both possible next instructions before it knows which one to use. |
| [Composition](https://attilio-castano.github.io/pinwheel/experiments/composition/) | Three old I²C instructions can stay in memory after a switch to SPI. A program number lets the chip reject a late I²C start command. |

**Formal co-design works in both directions.** Two registers changed the
rule for completing a write. The width of a pulse determined which
instructions share a memory row.

## Inside the repository

The I²C write targets the [128-slot reactive engine](Pinwheel/Compile/I2C.lean#L36-L49).
Read [why the old check had to fail](Pinwheel/I2C/Latency.lean#L24-L48),
then [compare the two revisions](https://attilio-castano.github.io/pinwheel/evidence/#write).
Follow the [new rule](Pinwheel/I2C/Controller.lean#L89-L93) to
[instruction 77](Pinwheel/Compile/I2C.lean#L45) and the
[unchanged theorem](Pinwheel/Compile/I2CProofs.lean#L83-L88).

The later [8×4 streaming design](docs/jane-street-8x4-entry.md) shown above
has 64 instruction slots and two queues for host data.

- **Circuit** · Follow the [signals and registers in Lean](Pinwheel/Hardware/Circuit.lean#L5-L21)
  through [CIRCT to SystemVerilog](docs/architecture.md#hardware-and-program-paths).
- **Proof** · A [64-byte I²C read](docs/protocols/streaming-ready.md#complete-reads-under-service-and-exact-fault-prefixes)
  completes under stated host and device conditions. [One scenario](PinwheelWitness/I2CRead.lean#L97-L116)
  satisfies them from any initial digital package state.
- **Simulation** · The generated RTL and gate netlist agreed at the public
  pins for [four programs and 22,323 clock edges without an intervening reset](docs/research/streaming-8x4-jane-street-behavior-20261115.md#four-programs-on-one-instance).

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
