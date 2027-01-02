# What can one repeated guard remember?

The [adder](collective-carry.md) keeps carry in the time left
before a match can be accepted. What other updates can we write
into the same kind of state? Fix a non-transmitting, non-receiving
guarded stream. Ignore startup and give it enough hits to finish
the experiment. Any externally driven input waveform is allowed.
In this model we can classify **all** updates.

## From a pulse to a transformation

Let p be the low duration plus the high duration plus two.
Let q be the number of raw clock ticks left until the next test.
At zero the guard can keep testing every tick. Otherwise it has
to wait. Expose the Boolean guard result even on ticks it ignores.

| Raw tick | New phase |
| --- | --- |
| Test passes | q − 1 modulo p |
| Test fails | max(q − 1, 0) |

Two distinct states can coalesce forever. Three states can rotate.
It is impossible to exchange the first two phases in a triple
while fixing the third, **even with spare phases and unlimited time**.

[Cycle.classification](../../Pinwheel/Collective/Orientation.lean)
(in namespace `Cycle`) gives an exact description. A map f on
0 through p − 1 is realizable precisely when it admits a nondecreasing
integer lift g on the naturals satisfying

\[
  g(i+p) = g(i) + p, \qquad g(i) \bmod p = f(i)
  \quad (0 \le i < p).
\]

Each tick has such a lift. Composition preserves the property.
For sufficiency choose m minimizing g(i) − i. Rotate the inputs so
the cut is at m. Now h(i) = g(m+i) − g(m) lies between i and p
on the unrolled interval and fixes both ends. For i from p − 1
down to 1, drive a period with matches everywhere except [i,h(i)).
This moves i to h(i), leaves smaller phases for later, and preserves
the images already fixed. Rotate the result back by g(m) modulo p.
The construction uses fewer than p² + p raw ticks.
[Cycle.lean](../../Pinwheel/Collective/Cycle.lean) checks the merge
and sweep. The negative test is `Cycle.noExchange`.

This is the classical monoid of transformations preserving cyclic
order. [Catarino and Higgins](https://arxiv.org/pdf/2611.20987#page=9)
in particular describe its cyclic subgroups. The
[generator result recalled in Algebra and Discrete Mathematics](https://m.mathnet.ru/links/5a451c3a6ff4a4f6092aefa31cd1ac46/adm514.pdf#page=3)
explains why two tick types suffice. Follow a failed tick by p − 1
passing ticks to send 0 to 1 and fix every other state. Together
with rotation, this gives the standard generators. The useful hardware
questions are how to compile into legal TX cells, how long the
result takes, what survives observation, and how to exceed this class.
Sources checked 2026-12-29 UTC.

## Can ordinary TX produce all these actions?

The TX body can carry several equal ticks but each boundary has a
fixed drive. [Expansion.lean](../../Pinwheel/Collective/Expansion.lean)
implements a k-phase machine with a stride of k², storing phase q
at kq. Use symbols of k data clocks and a high boundary, active high.
For each logical tick, send its value followed by k − 1 ones.
The first k clocks perform the desired tick on the scaled phases.
The following k² clocks make a complete turn. `Cycle.symbols_iff`
proves both directions for positive k.

This gives variable lengths. One logical tick costs k TX bits and
k(k+1) clocks. The durations in this chip range from 1 through 256,
so the guard stride alone restricts this construction to k = 2…22.
One also needs finite START counts, timely data, a way to enter the
first phase and a way to observe it. No such limits are imposed by
the abstract characterization.

## A toggle that a fixed hit count cannot implement

With a fixed number of matches per column a later first eligible
time can only push the next one later. The [fixed-count
proof](../../Pinwheel/Collective/Greedy.lean) excludes a toggle.
Allowing the number of matches to vary changes the answer.

The [parity experiment](../../scripts/collective/parity.py)
uses the two lines X and G of the adder. Alice and Bob send 001
for zero and 111 for one. Each symbol has a three-clock body and
a low boundary. X low is active. The guard has stride six, with
three low clocks and one high. Store even at q = 1, odd at q = 5.

| Incoming | Both inputs one | Hit positions in 12 clocks | Outgoing |
| --- | --- | --- | --- |
| Even | No | 1, 7 | Even |
| Odd | No | 5, 11 | Odd |
| Even | Yes | 3, 11 | Odd |
| Odd | Yes | 7 | Even |

A match at e releases G at e+4 through e+7. The reader samples
three clocks into the next column and thus records every prefix
parity. X stays active at the end. For n columns with T joint
ones, the guard has used 2n − floor(T/2) matches. Give it 2n+1
in total. The remaining matches convert the count into a completion
time of 10 + 12n + 3T + (T mod 2) clocks after launch. With a
reference clock one can recover **the entire count** from this
one completion. This costs three TX bits per sender per position.
Without the extra match, eight zero intersections can report seven
zeros and a one with no protocol error.

## All three-state updates allowed by cyclic order

[The ternary machine](../../scripts/collective/cycle.py) uses one
TX selector, a guard at stride nine and two readers. X is active
high. Represent the three states at raw phases 0, 4 and 8. Each
symbol has three data clocks and a high boundary. A transformation
is a triple of destinations in input order. Of 27 triples, only
the three transpositions are excluded.

* [Ternary.lean](../../Pinwheel/Collective/Ternary.lean) checks
  that the identity is missing at length 16. It keeps triples of
  distinct images, since merging any two precludes returning to
  the identity. Prefixing a zero rotates the states. A complete
  library at any shorter length would therefore give one at 16.
* [TernaryCodes.lean](../../Pinwheel/Collective/TernaryCodes.lean)
  supplies all 24 maps at exactly **17 symbols**. It also verifies
  composition for arbitrary sequences of operations. Requiring a
  leading zero raises the minimum to **18**. Both optima depend on
  this choice of state phases, stride, symbol and common length.
* A match at e releases G at e+8 through e+10. The readers sample
  G at offsets 3 and 7 past each frame, seeing 00, 10 or 01 for
  states 0, 1 or 2 respectively. The leading zero protects both
  taps if sampled up to two clocks later. Append one last zero
  to give the final decision the same protection as the others.

The complete pin test traverses all 72 state/operation pairs in
one continuous run. Delaying both taps one tick in the 17-symbol
case corrupts positions 41 and 71 (counting from zero). The leading
zero alone fixes 41. A trailing zero alone fixes 71. With both in
place all three tested offsets work. The Lean observation theorem
uses the phase and release rule. The separate simulation checks
startup, queue service, final match and host readback.

```sh
lake --no-cache build Pinwheel.Collective.TernaryCodes
python3.12 -B scripts/check-collective.py --tag phase-example \
    --suite parity --suite parity_controls --suite cycle --suite cycle_controls
```

See the [runner setup](collective-protocols.md#replay) for the
optional zero-delay gate comparison. The launch and sensing windows
refer to exact digital clocks and common pre-edge samples.

The [two-guard experiment](collective-feedback.md) tests the sharpest
restriction directly by trying to exchange two phases.
