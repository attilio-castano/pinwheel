# All sixteen Boolean functions on raw streams

Part of the [collective protocol study](collective-protocols.md).
A and B each send one private n-bit operand. D returns n bits, one
for each corresponding input pair, through its normal receive queue.
All sixteen two-input Boolean functions use the same four devices and
three pulled-up nets. **The table is a program parameter.** A new pair
of operands for the same function only requires data and START counts.

The interesting test is XOR. In one simultaneous sample a pulled-up
wire only tests whether all drivers have released it. With arbitrary
private encoding of a single bit on each side, the set of pairs passing
that test is a rectangle. Inverting the result gives the complement of
a rectangle. Neither set can be precisely the two unequal pairs. The
extra information here is when each party acts.

## Turning two bits into a time difference

| Device | Input 0 | Input 1 | Output 0 | Output 1 | Words | START |
| --- | --- | --- | --- | --- | ---: | ---: |
| A | G | unused | X | Y | 4 | n |
| B | G | unused | Y | X | 4 | n |
| C | X | G | G | unused | 3 | n + 1 |
| D | G | Y | G | unused | 3 | n |

The [programs](../../scripts/collective/logic.py) preload the transmit
queues before the start event. The three armed participants wait for G
to go low. D pulls it down. This is clock zero. D then waits for the
first Y marker, at clock 9. It releases G at 13 and uses it as a data
input. C can now drive pulses on the same net. Every driver either
sinks or releases throughout.

Each sender uses one three-phase cell lasting six clocks. A transmits
on X and periodically blanks Y. B transmits on Y and periodically
blanks X. For XOR the i-th position begins at s = 9 + 6i.

| Clock | X | Y | Use |
| --- | --- | --- | --- |
| s | A[i] | 1 | A can trigger C. Y is the preceding marker. |
| s + 1 | 1 | 0 | C must have a trigger by here. |
| s + 2, s + 3 | 0 | 0 | Both masks asserted |
| s + 4, s + 5 | 0 | B[i] | B can trigger D. |
| s + 6 | A[i+1] or final 1 | 1 | Latest trigger for D, start of next position |

Setting A[i] to one advances X by one clock. Setting B[i] to one
advances Y by two. The difference between the two event times therefore
identifies **both** inputs.

| A | B | C event | D sample | Difference | G for XOR |
| --- | --- | --- | --- | ---: | ---: |
| 0 | 0 | s + 1 | s + 6 | 5 | 0 |
| 0 | 1 | s + 1 | s + 4 | 3 | 1 |
| 1 | 0 | s | s + 6 | 6 | 1 |
| 1 | 1 | s | s + 4 | 4 | 0 |

For XOR, C sinks G four and five clocks after each X event. D reads
G at the Y event. A single two-clock low interval hits precisely the
equal pairs. For example, 01001101 and 00110101 give 01111000.
Both raw samples pass through the normal two-stage synchronizer.

## Synthesizing the other tables

Let l and h denote the low and high durations of C's guarded stream.
If it accepts an event from raw time t, the boundary and low phase
of the next cell cover t + h + 3 through t + h + 3 + l, inclusive.
The next eligible raw sample is at t + l + h + 2. Successive X
events can be as close as five clocks. That leaves three timing
choices. D always uses a four-clock rearm interval. The closest Y
events are four clocks apart.

| l | h | Offsets covered | Function with a low pulse |
| ---: | ---: | --- | --- |
| 1 | 1 | 4, 5 | A XOR B |
| 2 | 1 | 4, 5, 6 | (NOT A) AND B |
| 1 | 2 | 5, 6 | B |

Exchange the two output levels on C to complement the result. Holding
one level gives a constant. Invert either TX signal with the existing
cell bit. To exchange roles, swap the two source images and their output
indices. Private data stays on its original chip. D always has the same
words. The synthesizer enumerates 96 combinations of these choices,
using the first one for each table indexed by 2A + B.

**The last cell matters.** A final guarded cell would spend only one
clock at its low boundary before HALT restores the idle value. Give C
one extra cell. After the last payload bit the senders supply X = 1
at the last Y marker to let it finish. Removing the extra cell makes
XOR of 0 and 0 return 1 on an otherwise successful transaction.

## Why six clocks?

Suppose each input independently chooses one of two event times per
position. Allow any four offsets and either output polarity. C tests
membership in one interval at least two clocks wide. Both C and D need
at least four clocks before accepting another event. Permit every
transition between successive pairs of input bits.

A period of five or less leaves at most one clock of movement on
each track. Zero movement on either would lose an input. Shifting
both by one produces three consecutive time differences. The middle
one comes from a diagonal of the table. To get XOR we would have to
cover only that middle tick, or cover both ends without the middle.
Neither is possible. Six clocks suffice.

The [Lean model](../../Pinwheel/Collective/Temporal.lean) proves this
bound (`xor_period`) and excludes every simultaneous single-bit
encoding and decoder in the wired-AND model (`one_sample`). It proves
coverage of all tables (`universal`), correct rearming between windows
(`rearm`) and correct samples for arbitrary streams of inputs
(`stream`). These are theorems about pulse timing. They assume the
programs generate and capture the described events. A different
encoder, a wider wire interface or state carried across positions
can change the bound.

## Evidence and costs

```sh
lake --no-cache build Pinwheel.Collective.Temporal
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag logic-example --suite logic --suite streaming_xor
```

The 17-symbol input to each table covers every ordered transition between
consecutive input pairs. The tests check the entire resolved trace,
capture samples, completion edges, received data and releases. Separate
short streams test the missing final cell. The prefix checker in the
portable tests polls each raw track at the first eligible clock, including
the closest event spacings. [Gate replay](collective-protocols.md#replay)
uses the same input scripts.

The last Y marker is at 9 + 6n. All engines finish by 14 + 6n.
In the 64-bit XOR pin cases the last halt was at 397 clocks from G
and the full serialized host transaction took 4,918 clocks after
installation. The observer exports a whole word without reading and
combining the two source operands on the host. This is appealing when
the data is already local to the two senders. It gives no host-side
speed advantage when both operands are already in one processor.

All timings here assume a common clock, preloaded words and ideal
digital wires. In particular the early and late X cases are just
one clock apart.
