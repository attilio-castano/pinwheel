# A four-clock, one-wire link

Three unmodified Pinwheels share one data wire. One writes and two
listen. A falling start edge sets the phase for an entire fixed-length
transfer. Each listener captures alternate raw bits, so that both can
keep up with the public host. The payload occupies four core periods
per bit, or **12.5 Mbit/s in the digital model at a 50 MHz core**.
It is a custom link. The Ethernet PHY plays no part.

The [receive bound](collective-receive.md#a-lower-bound-with-the-actual-queues)
explains the choice of four. Two depth-two listeners cannot capture
833 or more raw bits in one burst of three ticks per bit under those
conditions, even with different assignments of the bits. For longer
inputs, four is the fastest *integer period* with one raw capture
per bit on these two equal-rate listeners. This leaves room for
other encodings, other resources and nonuniform spacing.

## The programs

The [three images](../../scripts/collective/line.py) use 3, 4 and
4 installed words. A single output on the sender fans out to input
0 on both receivers. The model uses a weak low before START when
the sender is disabled. Only the sender ever drives the wire.
Each chip has a quad host. The input clock, ground, host connections
and knowledge of the payload length are separate resources.

* The sender runs a pulse with 256 low clocks and four high clocks,
  a TX stream with one low and two high clocks per cell, then HALT.
  During both phases of a cell it transmits the actual bit. The
  boundary after every cell drives low.
* Both listeners wait high and then wait low. Each uses an unguarded
  RX stream and HALT. The even receiver uses low and high times of
  1 and 6. The odd receiver uses 5 and 2. With one boundary tick the
  period is eight for both. The different low durations are the
  entire demultiplexer.

Take tick zero at the beginning of the parallel STARTs after upload.
The marker goes high after 348 and low after 352. The first raw low
after the marker is at 353. Bit i appears after tick 354 + 4i and
stays through 356 + 4i. The appropriate listener reads the wire
before tick 356 + 4i. It captures that value two ticks later.
This places the sample at the center of three valid observations.
No receiver samples an intermediate Python update. At a common
edge all sample the same pre-edge drive state.

## Host traffic

The [host scripts](../../scripts/collective/slots.py) are fixed
before launch. A checked response is required for every command.
The driver holds one in-flight response per chip. No response
chooses the next scheduled edge.

| Host | START length | First exchange | Repeat | Payload |
| --- | --- | ---: | ---: | --- |
| TX | N | 245 | 256 | EXCHANGE64 with the next up to 64 bits |
| Even | ceil(N/2) | 538 | 256 | EXCHANGE0 with acknowledgement and up to 32 RX bits |
| Odd | floor(N/2) | 538 | 256 | Same |

Each exchange takes 248 clocks. The first two TX chunks arrive
after 336 and 337, before the shifter needs them at 354 and 482.
Thereafter the first new word arrives 18 clocks before use. Each
grant and reservation sees the queue **before** that edge. Apart
from the initial request, moving the exchanges 17 ticks later keeps
the stream exact. At 18 ticks late a one-tick stall still leaves
the sampled bits intact. At 19 ticks late both listeners read the
low boundary from bit 64 onward. All statuses can still report
success. The controls use a one at that position to expose the fault.

The first full RX chunks are produced at 606 and 610. Grants at 628
and pops at 629 clear them well before the next full pair. This
schedule works with a final partial word. The host interleaves
the two exported bit strings, acknowledges the final chunks and
releases all three devices. There is no data compression or packet
integrity check on this wire. The quad CRC protects individual
host messages. It cannot detect wrong sampling of the serial link.

## Replay

```sh
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag wire-example --suite line --suite line_controls
python3.12 -B scripts/check-collective.py --tag wire-max-example --suite line_max
```

The first pin test includes an odd 1,025-bit example, boundary
lengths, constant inputs and delayed refills. The second exercises
the largest 16-bit count, 65,535. The [standard replay options](collective-protocols.md#replay)
also accept the guarded functional gate model. These are digital
traces. They do not establish real fanout, pad timing or a line rate
on a board.

## How far can the clocks move apart?

[Drift.lean](../../Pinwheel/Collective/Drift.lean) uses the existing
[first-sample arithmetic](../../Pinwheel/Timing/Sampling.lean).
Let P be the TX period and R the period of one listener in common
positive integer units. Its initial phase is arbitrary within one
period. Assume R ≤ 2P. At a simultaneous edge a receiver reads the
old value. Its first low after the marker is strictly after 352P,
with a residual age A in 1..R. Every such age can actually happen.
The high interval is long enough to arm the second wait before the
first low, and the low lasts until that sample.

Measured from the falling marker, the condition for the assigned
bit i is

```
(2+4i)P < A + (3+4i)R ≤ (5+4i)P.
```

Allow an additional error of at most G units either way at each data
sample. For **all** positions in an N-bit burst and all phases, the
necessary and sufficient conditions on the sampling windows are

| Period of listener | Exact condition |
| --- | --- |
| R = P + d | 4N d + G ≤ P |
| R = P − d | (4N − 1) d + G ≤ P |

The proof uses the last bit and an extreme initial phase for necessity.
A listener responsible only for earlier positions can have more
room. `Line.lane` then applies the window to arbitrary payloads
and either assignment. It assumes a correctly timed TX waveform
and the indicated listening intervals. There is no hardware
measurement in this theorem. G applies after the marker has been
sampled. Setup, hold, marker distortion, slips, stalls and metastability
need their own treatment.

In `--suite drift` the chips run on **three independent clock tracks**,
including the hosts. Each receiver starts at its more difficult
phase. Both error directions occur on every run. The even listener
owns the last bit, which is a one.

| P | Even R | Odd R | Difference in the 1,025 exported bits |
| ---: | ---: | ---: | --- |
| 4,100 | 4,101 | 4,099 | None |
| 4,099 | 4,100 | 4,098 | Last bit only |
| 4,099 | 4,098 | 4,100 | None |
| 4,098 | 4,097 | 4,099 | Last bit only |

In the first passing case the last sample coincides exactly with a
transition. The digital endpoint convention matters. To get margin
for a physical interface use a positive reserve. The full 65,535-bit
count at G = 0 gives only about 3.8 ppm tolerance to period mismatch
over every phase. A common clock or shorter bursts are useful.
A stable offset of the common wire shifts the alignment marker and
the data together.
