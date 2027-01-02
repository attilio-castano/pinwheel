# Flow on one device or many

Start with a two-bit read. Pin 0 tells you **when** to start.
Pin 1 carries the bits. Save this as an ordinary Python file.
Run it from the repository root with
`PYTHONPATH=scripts python3.12 -B your_file.py`. Only Python is needed.

```python
from collective.flow import Every, Script, Wait, place

get = Script(Wait("0", within=4), Every(5, at=2, sample=1))
print(get.compile().words)
print(get.inspect(2))
run = get.trace(2, [3, 3] + [2]*5 + [0]*5)
print(run.hits, run.samples, run.rx, run.retained)
```

The count **2** is a START operand. The program takes three 64-bit
words including HALT. The raw inputs are two-bit integers, one per
tick. Input 0 first goes low at +2. The wait advances the clock to
+4, so the samples are at +6 and +11. The chip retains `10` at +17.
Try `[3]*4 + [2]*5 + [0]*5`. The guard times out at +6.
There is no sample. Change `within` to 5 to admit the late reply
and move the samples to +8 and +13.

## Connect a second program

A load cell converter uses the end of each clock train to select
the input and gain for the *following* read. Can you tell which
one was selected from only the clock? Try this digital input.
It models the data line explicitly, with the clock low when idle.

```python
from collective import protocols
from collective.flow import Every, Hold, Script, Wait

# DOUT falls at +3. Only the last of the 24 data bits varies.
listen = Script(Wait("1"), Hold(240), Every(10, at=2, sample=0))

for mode, last in [("A128", 1), ("A128", 0), ("B32", 0), ("A64", 0)]:
    dout = [3]*3 + [2]*235 + [2+last]*10 + [3]*60
    a = protocols.hx711(mode).trace(24, dout)
    clock = [int(p == "1") for p in a.pins()] + [0]*40
    b = listen.trace(3, clock)
    print(mode, int(a.rx, 2), b.samples, b.rx)
```

The second program hears no data wire. Its three samples fall at
+251, +261 and +271. For A128 the sender's final wait sees the old
data bit if it is high. The resulting **width of pulse 25** even
reveals the parity of the reading.

| Selection | Current reading | Clock alone |
| --- | ---: | --- |
| A128 | 1 | 000 |
| A128 | 0 | 100 |
| B32 | 0 | 110 |
| A64 | 0 | 111 |

Now let the suffix arrive two clocks late. Replace four ticks of
fixed delay with time to arm another wait.

```python
# Use the last case above, A64. Pulse 25 had started at +247.
late = clock[:247] + [0, 0] + clock[247:]
track = Script(Wait("1"), Hold(236), Wait("1"), Every(10, at=2, sample=0))
print(listen.trace(3, late).rx, track.trace(3, late).rx)
```

The fixed listener says `110`, a valid but incorrect mode. The
second listener waits for pulse 25 and reports `111`. The code
above feeds a recorded output into a second program. To run the
[actual pair](../../scripts/collective/sensor_clock.py) with a
simulated HX711, use the [local tools](README.md).

```sh
python3.12 -B scripts/demo-programs.py --clock A64 --value 0 --reader three --extra 2 --prove
python3.12 -B scripts/demo-programs.py --clock A64 --value 0 --reader wait --extra 2 --prove
```

The lab preserves the original image's internal phase split. Use
`Hold(n, change=(n-2, ""))` for that exact encoding of a released
hold of 236 or 240 ticks. The simpler holds above give the same
pins. The [clock study](../research/collective-clock.md) states
the assumptions on the gap, launch, sensor and delay.

## Let several devices answer at once

Give each of three devices a three-bit value. The following
program tests whether all three are equal. It also works when
every transmitter has a different delay of zero or one clock.

```python
from collective.flow import Hold, Site, fabric, nets

send = Script(Every(3, at=1), Hold(21, "0"))
source = Site(send, outputs=("line",))
read = Script(Wait("0", within=26), Every(22, at=20, sample=0))
board = fabric(a=source, b=source, c=source, reader=Site(read, inputs=("line",)))

job = board.load(dict(a=0, b=1, c=0, reader=1), lag={"a": 1, "c": 1})
print(nets(job.wires), job.budget())
```

The local counts push the beginnings of three low pulses to
+3, +6, +3 before propagation. The pulses last 21 ticks. The
reader starts its own clock at the first low it sees. **Is the
line high 22 ticks later?** In this example the first arrival is
+4, the last release is +27 and the sample at +26 gives RX 0.
Change `b` to 0. The reader gets 1 on the same installation.
Only the final bit needs to leave the network.

```python
from collective.bench import observe

result = observe(job, prove=True)
print(result["hits"], result["samples"], result["rx"])
```

`observe` runs the connected RTL. `prove=True` also checks the
quoted execution in Lean. The [complete program](../../examples/spread.py)
can test **any band of width k** without choosing its center. To
allow one unit of spread, add three ticks to both numbers in the
reader's `Every`. No sender changes. See the [proof and failure
case](../research/collective-interfaces.md#one-wire-and-a-moving-origin).

```sh
PYTHONPATH=scripts python3.12 -B examples/spread.py 0 1 0 --width 1 --prove
```

For a different kind of answer, [reserve a spare](README.md#write-a-fourth-program)
with `first_free`. A **time** can feed another search directly.
The date compiler constructs the same local scripts and ordinary
uploads. Inspect `program.scripts` before binding any private values.

## Language reference

Write `Script(*steps, idle="", fault=False)`. The [compiler](../../scripts/collective/contacts.py)
requires exactly one `Every`. Surround it with any number of waits
and holds within 64 words including the terminal. The count at START
is 0–65,535. A zero skips only the counted part. Use ordinary Python
functions, tuples and unpacking to share sequences of steps.

Pin strings run **from pin 0 on the left**. A missing or `-` character
releases an output or ignores an input. `"0"` sinks output 0,
`"-1"` drives output 1 high. Only two inputs and three outputs exist.
Times below are pre-edge ticks from START acceptance. Let `t` be
the current time, initially zero.

| Step | What happens | Advance |
| --- | --- | --- |
| `Hold(d, pins)` | Drive for d ticks. Optional `change=(k, other)` selects another pattern after k ticks, returning for the last tick. | d |
| `Wait(pattern, drive=pins, within=b)` | Test at t, t+1, … up to b times. The first matching raw edge wins. Omit b to wait indefinitely. | misses + 2 |
| `Every(p, at=a, sample=i)` | One raw observation per bit, first at t+a. Add `until=pattern` to begin a fresh poll at that edge. Capture on the match. Omit `sample` to skip RX. | 1 + count × p + misses + queue stalls |
| End of script | Return to idle and retain completion or an explicit fault. | 2 |

* Each step's first output appears at t+2. A wait's first two raw
  tests can therefore precede its own effect on a feedback wire.
  At +0 the **previous** program still owns the pins. At +1 the
  new idle setting takes effect. Use `before` for warm starts.
* `Every` uses `drive=(first, second)`. For a guard let g be 1,
  otherwise 0. Both a−g and p−a−1 must be in 1–256. With immediate
  credit the second pattern starts at t+a+3−g. A miss extends it.
  An empty guard always matches but still costs one test. A bounded
  poll accepts 1–255 tests. A timeout at a poll starting at u
  is visible at u+b+2 and preserves earlier samples.
* `send=i` replaces output i with each TX bit after reservation.
  `drain=True` releases on one and sinks on zero. `invert=True`
  complements the bit first. `last=(first, second)` can add enables
  or raise levels on the final bit. TX overrides its selected pad.
* Constant holds use the fewest possible words of 4–514 ticks each.
  A changing hold fits one word with k in 2–257 and d−k−1 in 1–256.
  `*place(u, step)` places the step's first test at offset u. Earlier
  stalls or waits still move the whole block.

### Shift the clock without changing its rate

Try `sample = Every(3, at=1, sample=0)`. With count 3,
`Script(sample)` reads at +1, +4 and +7. Both `Script(sample).delayed(2)`
and `Script(*place(3, sample))` read at +3, +6 and +9. They use the
same two-tick prefix, **`Wait("")`**. It releases the pads and its
empty test succeeds on the first edge regardless of the inputs. The
trace includes that hit at +0. The calendar lists only questions
that need an input or capture a bit.

There is no fixed released prefix of length one or three using waits
and holds without relying on the inputs. Both helpers reject these
gaps. Gaps of four ticks or more use ordinary holds.

## Reuse a peripheral

`from collective import protocols` gives [editable recipes](../../scripts/collective/protocols.py).
Each returns a `Script`. Counts below are the example transfers.
The peer, payload format and queue service remain explicit.

| Recipe | Words | Count | Contract |
| --- | ---: | ---: | --- |
| `uart()` | 9 | 8 | Receive one byte, including checks on start and stop |
| `i2c()` | 7 | 585 | 64-byte read with ACK slots and clock stretching. No local NACK branch |
| `spi()` | 4 | 64 | Full duplex, mode 0 or 2 |
| `jtag()` | 13 | 65 | Shift DR, change TMS on the last bit |
| `hx711(mode)` | 4–6 | 24 | Read once and select A128, B32 or A64 |
| `sni(5)` | 7 | 576 | Align once, then send a minimum frame at a fixed cadence |
| `sni(6)` | 6 | 576 | Earlier image, wait for the PHY on every bit |

Both [Ethernet programs](../research/ethernet-five.md) target **10 Mbit/s
SNI transmit only**. Five clocks per bit assumes a locked 50 MHz core
and timely refills. Six requires 60 MHz, above the physical design
target. Neither is a measured link or a complete Ethernet interface.

## Change protocols without a reset

This example needs the [RTL tools and Lean](README.md). Choose a
UART quarter-bit time `q` in both the program and the simulated peer.
Receive a byte and load a duplex SPI program into the same chip.

```python
from collective.bench import certify, connect, device, send_byte
from collective.protocols import spi, uart
from streaming_uart_compile import project

q = 5
serial, shift = uart(quarter=q), spi()
certify(serial, shift)

with device(serial, shift) as (host, chip):
    armed = host.load(serial.compile()).submit(bit_count=8)
    send_byte(host, chip, 0x96, quarter=q)
    first = armed.finish()
    byte = project(first.rx_bits, fault=first.terminal.fault)
    assert byte.payload_valid and byte.value == 0x96
    print(hex(byte.value))

    chip.device = None
    bus = host.load(shift.compile())
    bits = connect(chip, "spi", 64)
    second = bus.submit(bits, bit_count=64).finish()
    assert second.release is not None
    chip.device.check(second.rx_bits)
    print(len(second.rx_bits))
```

The arguments to `device` declare what you expect to observe. The
host still sends the actual words via `load`. `finish()` services
the queues, drains the reply and releases a successful transfer.
The serial peer detaches before the SPI peer takes over.

Check the printed directories. `certify` compares each script with
the decoded words in Lean. `device` records `pins.bin`. On normal
exit it reconstructs the uploads and credit times from the serial
frames and checks the observed execution against the scripts before
writing `pins-calendar.json`. For this example the first UART data
sample is at +200. SPI waits 235 ticks for service and retains at
+834. Each time is relative to that program's own accepted START.

Try changing **only** the expected first argument of `device` to
`uart(quarter=4)`. The byte can still be right. The upload check
catches the wrong claim. The automatic check expects a cold reset
followed by one successful transfer per upload on the standard quad
port. For a different session use `device()` and inspect the raw trace.

## What the tools check

1. `compile()` emits the existing checked image. `inspect(count)`
   bounds successful tests and retention assuming available queue
   credit. `None` as a time bound means no finite upper limit.
2. `trace(count, raw, tx="...", ready={i: t})` executes the source.
   TX is a chronological bit string. Reservation i cannot happen
   before tick t. Missing entries assume immediate credit. For
   example the SPI program with 64 bits retains at +599 with ideal
   credit and +834 with `ready={0: 247}`. Real host service matters.
   `--speak` writes `speak-calendar.json` beside the recording.
3. `fabric` checks a narrower contract. Use named passive nets,
   simultaneous launch, released idle, no active highs or TX, and
   at most 64 unserviced RX bits per site. Unused inputs read high.
   Supply a deadline to test an unbounded wait. The default uses
   the local counts. Choose a common deadline explicitly if those
   counts must stay private and the bound could change.
4. `collective.bench.certify(*scripts)` checks source and decoded
   words in Lean. `observe(job, prove=True)` checks a specific
   connected run. Inspect `Check.lean` and the
   [evidence boundaries](../research/collective-interfaces.md).
   Use a new tag for each full comparison.

```sh
python3.12 -B scripts/check-flow.py --tag flow-01 --prove
python3.12 -B scripts/check-dates.py --tag dates-01 --prove
```
