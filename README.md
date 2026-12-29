# Pinwheel

[**Jane Street ASIC competition**](docs/jane-street-8x4-entry.md) ·
[Change a running program](docs/jane-street-8x4-entry.md#change-a-running-program) ·
[Top-level RTL](src/tt.sv) · [Reproduce the checks](docs/submission.md)

Pinwheel is a programmable chip for talking to digital devices. We use
Lean to specify protocols, prove properties of the programs that implement
them and generate hardware. In simulation, we connect the circuit to
devices that react to the signals they see on the pins.

The [8×4 entry](docs/jane-street-8x4-entry.md) runs UART, I²C, SPI and JTAG
in succession on one pin engine. Try changing a sensor's next gain by
uploading two more instructions in simulation. You'll see why checking
only the first reading would miss a bug.

```sh
# Python 3.12+ and Icarus Verilog (iverilog and vvp)
python3 -B scripts/demo-entry.py --try-hx711 A64 --low-ticks 7
```

**Guard-03 passed the full local rehearsal.** The [competition checklist](docs/competition.md#entry-status)
tracks the public release, hosted precheck and filing.

**What if a device rejects a request halfway through a transfer?** Beyond
the competition design, an [experimental engine](docs/protocols/streaming-ready.md#checked-segments-and-combined-register-reads)
can choose the next instruction from the reply. [Can it fit in the same 8×4 area?](docs/research/status.md#research-beyond-the-entry)

## How the design started

**Can a programmable chip make the same timing guarantees as a circuit built for one job?**

In [Pinwheel’s original digital model](docs/engine/engine-model.md#proof-structure-and-checked-claims), yes.
One program sends a byte over [UART](Pinwheel/Compile/UART.lean#L63-L90).
Load another and the same engine exchanges a byte over [mode-0 SPI](Pinwheel/Compile/SPI.lean#L70-L99).
Lean, a programming language and proof assistant, checks that each program
matches its dedicated controller clock for clock.

**What if they agree on the wrong answer?**

In a simulated I²C write, Pinwheel received both acknowledgments.
The wires were free. The program and its reference controller reported a fault.

The proof of agreement covered every input history. The fix left the
generated hardware description and the file containing the theorem
byte-for-byte unchanged.

**[Read the interactive essay · Designing a chip and its specification together →](https://attilio-castano.github.io/pinwheel/)**

[![Signal and clock routes in the Pinwheel 8×4 streaming design](docs/explorer/routing.webp)](https://attilio-castano.github.io/pinwheel/#one-clock)

*The illustration shows the [November layout](docs/research/streaming-8x4-jane-street-release-20261114.md#executed-checks).
The [guard-03 entry](docs/research/streaming-8x4-guard-release-20261228.md)
uses the same RTL with repaired short paths and passed ten local Tiny Tapeout checks.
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
After the frame the wire idles high (`true`).

“Hold this pin high for four clocks” is one instruction.
The [compiler](Pinwheel/Compile/UART.lean#L10-L18) emits one per symbol,
storing the duration minus one, so `⟨3⟩` means four clocks.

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

## Which differences matter?

At clock 12 the wire goes low. Can the chip at the other end tell?
Behind [two input registers](Pinwheel/Hardware/InputLatency.lean#L23-L30),
a receiver on the same clock [still sees the high from clock 10](https://attilio-castano.github.io/pinwheel/#descriptions).

Turn the question around. How much can you change inside the chip
before a device on the wire can tell?

| Experiment | Finding |
| --- | --- |
| [Observation](https://attilio-castano.github.io/pinwheel/experiments/observation/) | Removing one register fixes a missed SPI bit. The I²C write still fails. |
| [Equivalence](https://attilio-castano.github.io/pinwheel/experiments/extra-clock/) | An extra tick in a one-byte I²C read can change a device’s reply. Replacing an entire queue can leave every pin unchanged. |
| [Architecture](https://attilio-castano.github.io/pinwheel/experiments/architecture/) | A decision arrives too late to fetch the next instruction. Reading both choices together saves the tick. |
| [Composition](https://attilio-castano.github.io/pinwheel/experiments/composition/) | A program switch can leave 192 bits of old code in memory. Nine unread samples block it. |

Pinwheel’s protocol rules, compiler and circuits are written in Lean.
Trying to prove they agree changed all three. Two registers forced a new
rule for completing a write. A pulse width determined which instructions
share a memory row. That is **formal co-design**.

## Inside the repository

The [128-slot reactive engine](Pinwheel/Compile/I2C.lean#L36-L49) could
branch on a reply. The original I²C check [had to fail](Pinwheel/I2C/Latency.lean#L24-L48)
because it saw Pinwheel’s own signal.
[Compare the revisions](https://attilio-castano.github.io/pinwheel/evidence/#write)
from the [controller rule](Pinwheel/I2C/Controller.lean#L89-L93) through
[instruction 77](Pinwheel/Compile/I2C.lean#L45) to the
[unchanged theorem](Pinwheel/Compile/I2CProofs.lean#L83-L88).

The later [8×4 streaming design](docs/jane-street-8x4-entry.md)
has 64 instruction slots and two queues for host data.

- **Circuit** · Follow the [signals and registers in Lean](Pinwheel/Hardware/Circuit.lean#L5-L21)
  through [CIRCT to SystemVerilog](docs/architecture.md#hardware-and-program-paths).
- **Proof** · A [64-byte I²C read](docs/protocols/streaming-ready.md#complete-reads-under-service-and-exact-fault-prefixes)
  completes under stated host and device conditions. [One scenario](PinwheelWitness/I2CRead.lean#L97-L116)
  satisfies them from any initial digital package state.
- **Simulation** · The generated RTL and gate netlist agreed at the pins for
  [UART, I²C, SPI and JTAG over 22,323 clock edges](docs/research/streaming-8x4-jane-street-behavior-20261115.md#four-programs-on-one-instance)
  without a reset between programs.

[Technical evidence · Why did twelve clock rises yield eleven samples? →](https://attilio-castano.github.io/pinwheel/evidence/#read)

## Try it locally

Run UART, I²C, SPI and JTAG on one instance of the 8×4 RTL. Then try
a load-cell converter program written after layout, including a control
that reads the right data but selects the wrong gain. This needs Python
3.12+ and Icarus Verilog (`iverilog` and `vvp` on your path).

```sh
python3 -B scripts/demo-entry.py --sensor
```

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
