# The carry is the time of the next test

Ask two owners to add unsigned words. They send independently encoded
bits on one pulled-up line X. A third chip C watches X and drives a
second line G. A fourth chip D starts the operation and reads the sum
from G at a constant rate. **The carry between positions is the instant
at which C becomes eligible to test X again.** Nobody tells C the
carry. C receives no TX data. It never branches to an arithmetic
instruction.

For example, with the installed programs and the same START counts,
108 + 90 gives 198, 255 + 1 gives 256 and 255 + 255 gives 510.
All four chips have three instructions apiece. The host on D sees
the little-endian sum, including the overflow bit. It can decode it
without either input or a timestamp. The [simulator](../../scripts/collective/carry.py)
checks each sum by independent integer addition.

## Reconstructing the operation

All chips use a common digital clock. Drives are low or released.
Everyone on an edge sees **pre-edge** values. X joins outputs A0 and
B0 to input C0. G joins outputs C0 and D0 to inputs A0, B0, C1 and
D0. Each chip has an independent quad host.

For w data positions use n = w + 1 columns, least significant first.
Finish with an all-zero pair to collect the carry. The two encoders
expand only their owner's operand, as follows in transmission order.

| Local bit | A | B |
| --- | --- | --- |
| 0 | 0111100 | 0111100 |
| 1 | 0110010 | 0001110 |

| Chip | First instruction | Stream | START |
| --- | --- | --- | ---: |
| A, B | Hold X low until G low | TX, 2 low and 2 high, use output enable | 7n |
| C | Release G until G low | Test X high, 2 low and 3 high, sink G in high | 4n |
| D | Sink G, 1 low and 1 high | RX, 30 low and 4 high | n |

Each program ends with HALT. At launch, D sinks G. The first body
of A and B begins five pre-edges later. Call this **tick zero**.
A code bit holds X for four ticks, then both transmitters release
it for one. Thus the code AND, expanded as 0 → 00001 and 1 → 11111,
gives 35 ticks per column. Even 0000000 would give seven short highs.

C accepts the first high at or after its eligible time. After an
acceptance at raw tick s it cannot accept another before s + 7. A
nonfinal match releases G at s + 6 through s + 8 inclusive. After
the last match the terminal release persists. The two sampler stages
are included. D looks at G at **tick 27** of each column, so it sees a
one exactly when a match occurred at 19, 20 or 21. The last event
of a column comes later than that.

| A | B | Carry in | First eligible | Four matches | Sum | Next eligibility in next column |
| ---: | ---: | ---: | ---: | --- | ---: | ---: |
| 0 | 0 | 0 | 1 | 4, 11, 18, 29 | 0 | 1 |
| 0 | 0 | 1 | 6 | 6, 13, **20**, 29 | 1 | 1 |
| 0 | 1 | 0 | 1 | 4, 14, **21**, 29 | 1 | 1 |
| 0 | 1 | 1 | 6 | 9, 16, 23, 34 | 0 | 6 |
| 1 | 0 | 0 | 1 | 4, 11, **19**, 29 | 1 | 1 |
| 1 | 0 | 1 | 6 | 6, 13, 24, 34 | 0 | 6 |
| 1 | 1 | 0 | 1 | 4, 14, 24, 34 | 0 | 6 |
| 1 | 1 | 1 | 6 | 9, **19**, 26, 34 | 1 | 6 |

The very first eligibility is zero. Every code starts with a zero,
so this has the same effect as one. After a column subtract 35 from
the final match plus seven. The result is either 1 or 6. A pair 00
resets the carry, 11 sets it, 01 and 10 keep it. In the last row,
the **second** match emits the sum. Watching only the third one
would fail.

## Tests that can fool the host

The eight operand positions in 108 + 90 visit every row above once.
Including the ninth column, sampling one tick early returns **453**,
the intended time returns **198**, and one tick late returns **130**.
All three transfers succeed and release. The response CRC protects
the packet after capture. The wrong results are already inside it.
[The timing proof](../../Pinwheel/Collective/CarryPins.lean) shows
that tick 27 alone works for every row among ticks 2 through 34.

This is a strict digital contract. The one-tick releases on X must
be visible, the senders must line up and a TX pause can shift or
introduce events. Real pull-ups, propagation, skew, transition rates
and metastability are not covered. Anyone who can observe the wires
can also learn about the operands.

## How the codes were found

The [search](../../scripts/collective/carry_search.py) starts with
*joint* binary codes, one for each input pair. Simulate a greedy
guard starting at every phase. Group codes by their action on a
candidate pair of phases x < y and by the number of matches. Use
one reset, two identity and one set code. Intersect the masks of
sample times at which each produces the required sum polarity.

A solution exists for independent senders exactly when the joint
masks obey

\[
  U_{00}\mathbin{\&}U_{11}=U_{01}\mathbin{\&}U_{10}.
\]

Necessity follows by expanding the four pairwise ANDs. For sufficiency
take A's code to be the union of each row and B's the union of each
column. Any extra bit in their intersection was in both entries of
the other diagonal, hence in both entries of this diagonal as well.

The bounded search first finds a 33-clock solution with 11 symbols,
three ticks per symbol and six matches. The 35-clock design uses
seven symbols and four matches. It saves four TX bits per owner per
column and leaves time for sustained host refills. The 33-clock
result is a search result. Only the 35-clock design is used in
these chip trials.

The search uses a fixed released boundary at the end of each slot,
a positive high guard, stride p ≥ 4, fixed phases 0 ≤ x < y < p,
an unchanged early trajectory when started at zero, equal numbers
of hits, and a single positive sample at offsets p+1 through F−1
in the F-tick column. It enumerates periods through the chosen limit.
The reset row requires y + mp ≤ F + x for m hits. The proof below
excludes m < 3. This leaves a finite search over strides, lengths,
integer slot widths ≥ 3 and positive low and high durations.
It gives no global speed limit for Pinwheel.

## Three matches are necessary and sufficient with free masks

Relax the transmitter. Give each sender complete freedom to choose
a level at every tick as a function of its own bit. Keep greedy
high tests, stride p, one early and one late phase, and a common
hit count. Allow the decoder to see *all* hit times in this column.
The early phase means zero.

* Zero hits cannot distinguish the two sums for fixed inputs.
* With one hit, resetting a late start to early requires the final
  early hit to be visible from the late phase. The same hit time in
  a propagating column is then visible from the late phase too.
  It would reset the carry.
* Suppose two hits suffice. Call the early and late phase dates x
  and y, and let u be the last hit giving early in the next column.
  Reset from late forces u ≥ y + p. Both mixed rows offer u when
  started early. By independence, 11 must also offer it. The first
  hit on 11 from early has to precede y, or its whole hit history
  would be identical from both starts despite different sums.
  Therefore 11 from early is eligible again by u. It cannot reach
  the later final hit required to generate carry.

[Greedy.lean](../../Pinwheel/Collective/Greedy.lean) proves the
obstructions. [Three.lean](../../Pinwheel/Collective/Three.lean)
attains the bound in **19 ticks** with phases 0 and 3, stride 5,
and a single test at tick 8 for hits in ticks 2–4. The masks in
hexadecimal, low bit first, are A = (245ad, 24d36) and
B = (2492d, 244b6). The matching example needs arbitrary tick
masks. It is not a 19-clock Pinwheel program.

There is also a general obstruction at any fixed match count.
For a given input waveform each greedy hit time is an increasing
function in the weak sense of the preceding eligibility time.
Their composition cannot reverse two ordered phases.
`Greedy.no_toggle` excludes toggling a stored bit by this mechanism
alone. The carry functions are monotone in the incoming carry.
Composing them is order sensitive. A reset followed by a set leaves
one, and a set followed by a reset leaves zero.

## What Lean checks

1. [Carry.lean](../../Pinwheel/Collective/Carry.lean) consumes an
   unbroken raw trace, without resetting at column boundaries.
   `addition` proves the arithmetic invariant by induction, including
   the final carry. `full` checks the extra zero pair.
2. [CarryEngine.lean](../../Pinwheel/Collective/CarryEngine.lean)
   matches the seven eligibility states to C's actual engine phases,
   countdown and remaining count. [CarryPins.lean](../../Pinwheel/Collective/CarryPins.lean)
   gives the pre-edge output enables at every tap.
3. [Ledger.lean](../../Pinwheel/Collective/Ledger.lean) uses the
   existing bit trace to account for the sender shifter, accepted
   chunks and FIFO. [Span.lean](../../Pinwheel/Collective/Span.lean)
   follows an unguarded cell for arbitrary low and high durations.
   [CarryIO.lean](../../Pinwheel/Collective/CarryIO.lean) applies it
   to both senders and D. [CarryLink.sum](../../Pinwheel/Collective/CarryLink.lean)
   proves the exact length and value in the reader's exported bits
   followed by the RX queue and shifter. It assumes the four step
   histories are aligned at the first stream boundary, ideal wiring,
   no reset, enough room on D at each reservation, and that bit i is
   accepted before the boundary at 5i on each sender. Refills and
   concurrent exports are allowed. The counters must fit.
4. [Two finite executions](../../PinwheelWitness/Carry.lean) start
   from arbitrary power-up registers of four typed packages. They
   reset with inputs tied low, load the three-word programs separately
   and then connect the pins. [The scripts](../../Pinwheel/Collective/CarryBoot.lean)
   check 108 + 90 and 255 + 1. The [correspondence proof](../../Pinwheel/Collective/Quad.lean)
   reconstructs the reader's 208-bit reply from UO[3:0] on the host
   clock, checks its decoded value and CRC, and establishes release.
   The second case catches a bit reversal that the first palindrome
   would miss.

## Cost and replay

For one byte the pin script takes 981 clocks to reset and install on
each independent port, then 1,581 clocks per addition, including the
acknowledgement and releases. The active columns take 315 of those
clocks. Each operand uses 63 TX bits, so both fit before launch.
At 1,024 bits, each sender uses 7,175 TX bits and 113 data commands.
The script takes 37,354 post-installation clocks. The count limit
is floor(65535 / 7) − 1 = **9,361 operand bits**. The limit test
uses 585 repetitions of the eight-transition case followed by a
4,681-position carry chain.

Sending the two words to an ordinary host for addition would usually
cost less. This example asks whether a set of fixed programs can
perform a stateful operation with only two digital signal lines
between the four chips. It charges both the expansion and the four
quad interfaces separately.

```sh
lake --no-cache build Pinwheel.Collective.CarryBoot
LEAN_NUM_THREADS=1 lake --no-cache build PinwheelWitness.Carry
python3.12 -B -m unittest test.test_collective.Carry
python3.12 -B scripts/check-collective.py --tag carry-example \
  --suite adder --suite adder_controls --suite adder_cold
python3.12 -B scripts/check-collective.py --tag carry-lengths \
  --suite adder_long --suite adder_limit
```

Use fresh tags and the [shared runner setup](collective-protocols.md#replay).
The cold cases compare independent Lean traces to simulator edges.
The other cases predict both wires, all four halt edges and host
data. The gate model is functional and has no path delays.
