# Splitting a stream by time

A Pinwheel can drive the [five-clock Ethernet example](ethernet-five.md)
faster than one copy of the same device can drain it. One simple way to
put all 576 bits back together uses only the existing TXD and TX_EN
outputs. Attach two listeners. Change the division of low and high
time in one program word on each. They now receive alternate bits.

This is a synchronous digital link between Pinwheels. The two receivers
observe the transmit interface. They do **not** implement a PHY's
RX_CLK, RXD and CRS interface.

## The cost at the host

Each successful export removes at most one 32-bit chunk. The 64-bit
field on a response does not imply 64 bits of RX service. TX can stage
two chunks. RX samples one queue head, then clears its pending flag.
See the [host transition](../../Pinwheel/Program/StreamingHostExecution.lean).

[Rate.lean](../../Pinwheel/Collective/Rate.lean) proves a lower bound
against the actual quad frontend. From a successful RX pop to another
attempt takes **at least 246 core clocks**. From a rejected attempt
it takes at least 245. The potential in `distance` counts the minimum
steps remaining at each phase. On an ordinary non-reset step this
number drops by at most one. Starting a response or request costs a
separate sample. Each required SCK rise needs a preceding low. A
premature close or duplicate cannot start a fresh export early.
A fresh response frame thus needs 105 edges and a request 89.
The remaining time pays for staging, response setup, 48 CRC steps
and the next admission. The invariant allows an active frame only
in phase zero, with its direction matching READY. It holds at reset
and is preserved for arbitrary host and status inputs.

The [single listener](../../scripts/collective/solo.py) actually reaches
246. The last deselected sample doubles as the prelude of the next
request, and RX-only work finishes a clock before two-beat TX. For a
first sampled bit at 25 and capture at 27, the first full RX chunk
enters the queue at 182. A grant at 183 can pop it at 184. The next
two pops are at 430 and 676. A word arrives every 160 clocks. With
the depth-two queue full the receiver has to pause before reserving
its 129th bit, even with an empty partial register.

The public-pin controls put ones at one-based positions 32, 64, 96,
128 and 129. With a count of 128, the engine finishes at 666 and
exports the intended bits. At 129 it finishes at 682, eleven clocks
late, with a zero in the last position. The response CRCs and final
RELEASE are still good. This example drives the input directly with a
predicted pad waveform.

## Two listeners

The [three-chip experiment](../../scripts/collective/lanes.py) runs
the **unchanged** seven-row TX program and sends all its original host
commands. Both listeners have three rows each. They use TX_EN on input
1 to leave a wait, receive a stream on input 0 and halt. No high
guard is needed on the stream. Before START the transmitter outputs
are disabled and the link model assumes weak lows.

| Listener | Low | High | Period | First raw sample | Received positions (zero-based) |
| --- | ---: | ---: | ---: | ---: | --- |
| Even | 1 | 8 | 10 | 25 | 0, 2, …, 574 |
| Odd | 6 | 3 | 10 | 30 | 1, 3, …, 575 |

All three clocks use the same pre-edge state. TX_EN goes high after
tick 21. The first raw high at 22 clears both waits at 24. Fetch
and reservation use 25 and 26. The even receiver captures at 27
using raw tick 25, the odd receiver captures at 32 using raw tick 30.
Longer low time offsets the odd sample by exactly one transmitted
bit. Its shorter high time keeps the total period and halt edge equal.
Both finish at 2906. Three independent quad ports handle upload and
traffic. Each RX host requests 288 bits and reads nine full chunks
with 320 clocks between requests, then acknowledges and releases.
The host interleaves the two ordinary responses and checks the frame
residue. Neither listener needs a copy of the payload.

In the ideal common-clock model, delay TX_EN by E ticks and TXD by D.
A raw bit is valid on four observations, from its nominal sample
minus two through that sample plus one. Hence **−2 ≤ E − D ≤ 1**
suffices at every position. The control suite tries both endpoints
and both adjacent failures. One more tick either way puts every read
on a boundary where TXD is zero. The host receives a cleanly exported
576-bit all-zero string. Checking the wire and frame is essential.
Real delays, clock skew and the extra load from a second receiver
need independent qualification.

```sh
lake --no-cache build Pinwheel.Collective.Rate
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag receive-example \
    --suite single_limit --suite striped --suite stripe_controls
```

Use the [replay instructions](collective-protocols.md#replay) to check
the gate model as well.

## A lower bound with the actual queues

[ReceiveBound.lean](../../Pinwheel/Collective/ReceiveBound.lean)
connects the service calculation to a depth-two Ready session.
Start with an empty RX queue and partial register, valid structural
invariants and a regular host state. Use ordinary busy transitions
without reset or timeout. Every capture strictly before the last
one in the study is nonfinal. No assumption about the contents of
the data, successful delivery, a particular program or a well-behaved
host is needed.

Let B be bits captured so far and P the number of actual queue
pops. At an edge in this interval

```
B = 32P + 32 × queued words + partial bits.
```

The equality follows from the real engine update, reservation and
queue rules. Before another capture there can be at most 63 bits
outside P. There must be room to receive, even when no chunk will
be emitted on that edge. The earliest first pop after 32 captures
at interval p is tick `31p + 1`. Further pops cost at least 245
clocks each, even allowing a rejected simultaneous host action.

* `Receiver.capacity` bounds arbitrary arrival schedules.
* `Receiver.periodic_bound` shows that a capture following 64 + 32n
  earlier periodic captures needs `31p + 1 + 245n < (64 + 32n)p`.
  At p = 5 and n = 2 this requires 646 < 640. Thus one device
  cannot reach bit 129 at that cadence. The earlier test reaches 128.
  At p = 7 and n = 11 the inequality fails as well. Any stream of
  at least 417 evenly spaced captures needs p ≥ 8.
* `Receiver.volume` allows a listener to skip arbitrary positions.
  In a span S ending at its final capture it can take at most
  `64 + 32 × ceil(S/245)` bits. Even the first pop is credited
  immediately for this loose bound.
* `Receiver.two_at_three` permits two independent listeners with
  arbitrary assignments and starting times. If each uses at most
  3N ticks to capture its share of N raw bits, N ≤ 832. This is a
  ceiling, with no claim that 832 is reachable.

These statements concern raw RX captures in one session on each
device. Coding, compression, an external store, faster receivers
or additional devices change the question.

```sh
lake --no-cache build Pinwheel.Collective.ReceiveBound
```
