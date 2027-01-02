# Changing the function at every bit

A and B each send a private bit per position. A third participant C
chooses a different Boolean function at each position, without seeing
either operand. D receives the answers, one bit per position. **All
four programs stay installed** even as the functions change. The only
function-dependent traffic is C's ordinary TX data.

For example, take A = 1010 and B = 0110. Ask for XOR, AND, OR and
equality from left to right. C sends 0110 1000 1110 1001. D returns
1011. The asymmetric functions are the harder test. For a function
that only accepts 01, C must send 0100.

## How two event times select one table entry

Use the [three existing lines](collective-logic.md). Connect A's
otherwise unused output 2 to X as well. X has drivers A0, A2 and B1.
Y has A1 and B0. G has C0 and D0. A and B listen to G, C to X and G,
D to G and Y. Each connection is an ideal pulled-up line. A and B run
together, once every four C and D clocks. Count time in fast clocks.

| Chip | Job | Words | START | TX | RX |
| --- | --- | ---: | ---: | ---: | ---: |
| A | Open the X window early for zero | 4 | n | n | 0 |
| B | Open the Y window early for one | 4 | n | n | 0 |
| C | Drive one truth table on G per frame | 3 | 4n | 4n | 0 |
| D | Sample G when Y opens | 3 | n | 0 | n |

Preload all TX streams. The first three chips wait for G low. D sinks
it for nine ticks and releases it. C already has the first bit ready
by then. Let q be the number of ticks to the first slow edge at or
after the initial low, from zero to three. The first frame starts at
33 + q. Each frame is 24 ticks, or six slow clocks.

B starts one slow clock before A. In each frame A releases X at its
boundary, then presents its bit from tick 4. B masks X low at tick 8.
A takes over that mask at tick 12, through tick 23. On Y, A holds B's
data invisible until tick 12. B releases Y at its boundary at tick 20.
Thus X stays low starting at tick 4 or 8 and Y stays high starting at
tick 12 or 20. Both windows end with the frame.

C transmits one bit while waiting for X low. Its stride is five.
Consequently it consumes **exactly four** bits per frame.

| A | X events | G carries column 0 through | Column 1 | Column 2 | Column 3 |
| --- | --- | ---: | --- | --- | --- |
| 0 | 4, 9, 14, 19 | 8 | 10–13 | 15–18 | 20–23 |
| 1 | 8, 13, 18, 23 | 12 | 14–17 | 19–22 | 24–27 |

All ranges include both ends. The empty tick between columns is a
released boundary. Column 0 of the next group starts at tick 1 or 5
of its frame, in time for either sample. D rearms 12 ticks after Y
first goes high. This is late enough to leave the current window and
early enough for the next one.

| A | B | D samples at | Column at that time | C's TX order |
| --- | --- | ---: | ---: | --- |
| 1 | 1 | 12 | 0 | first |
| 0 | 1 | 12 | 1 | second |
| 1 | 0 | 20 | 2 | third |
| 0 | 0 | 20 | 3 | fourth |

The [encoder](../../scripts/collective/table.py) takes a nibble with
bit index 2A + B and emits bits 3, 1, 2, 0. Only the function owner
has to do this permutation. Neither sender expands its input or
needs to know the other's input or the function.

## Bounds

[Lean](../../Pinwheel/Collective/Lookup.lean) proves two separate
limits and the timing construction.

* `capacity` proves that for n independent tables any fixed-length
  encoding of their owner’s data needs at least 4n bits. A decoder
  that knows both addresses for free can reconstruct all 4n bits by
  running the same payload at four constant address pairs. This
  counts the entire function-dependent message. Clock selection,
  variable framing or another side channel would have to be counted.
* `lower` proves that this architecture needs at least 24 fast clocks
  per frame. It allows the table owner any permutation of the four
  independent entries. The event tracks must each be a continuous
  suffix. The sender boundary lasts k ticks. The earlier X opening
  immediately follows it. The second opening is at least k ticks later.
  The frame length F is a multiple of k. The guard stride is p,
  with p ≥ h + 3 for a high duration h ≥ 1. The fourth X event
  must fit, a fifth cannot fit and both guards must rearm for every
  transition. See `Frame` and `Reads` for the precise hypotheses.
* `frame`, `rearm`, `unique` and `selected` check that the described
  numbers meet the timing conditions, leave the next frame ready and
  select exactly the intended bit, including the effect of the preceding
  frame on the start of column zero.

To see why the period bound is tight, let d be the difference between
the two X openings. A fifth early hit is ruled out by F ≤ k + 4p.
A late-to-early transition requires d + 4p ≤ F. Since d ≥ k, necessarily
d = k and F = k + 4p. Fitting the fourth late hit forces k < p.
Therefore at each Y time, varying A must select two adjacent entries.
The two Y times must select disjoint pairs in increasing order.

Write u and v for the early and late Y times. The first pair requires
u ≤ 2k + h + 2. The second requires v ≥ k + 2p + h + 4. A fixed
reader stride requires v ≤ 2u. Together these imply p + 3 ≤ 3k.
With p ≥ 4 we have k ≥ 3. For k = 3 the frame alignment requires
p divisible by three, giving F ≥ 27. For k ≥ 4 we get F ≥ 24.
This result leaves open different window shapes, clocks, feedback,
operand encodings and numbers of wires.

## What passed and what failed

```sh
lake --no-cache build Pinwheel.Collective.Lookup
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag changing-example --suite changing_table --suite table_control
```

The portable test checks all 4,096 adjacent pairs of input and
function symbols in all four launch phases. The public-port run
covers all 64 symbols, including four full preloaded groups of
sixteen functions and three shorter runs. It checks all three lines
at every tick, the four halt times, responses and releases. Sixteen
positions use all 64 bits of C's preloaded TX storage. In this test
the engines finished by tick 424 after G went low. The serialized
host procedure used 12,312 fast ticks for each full transfer after
program installation.

Moving the B clock one fast tick earlier than A can break the lookup.
Use 00 as the input and an all-zero table. D samples tick 19 instead
of 20. X follows the same schedule, so tick 19 is the released boundary
before the fourth bit. D returns 1. All four exchanges succeed and
release. This is a digital example of a silent error even with ideal
synchronizers and exact clock frequencies. The bounds above describe
the event model. They do not establish a physical clock rate or a
margin on real wires.
