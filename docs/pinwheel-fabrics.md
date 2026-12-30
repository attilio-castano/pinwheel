# Pinwheel — an experiment in provable programmability

The last demonstration I want to give with Pinwheel starts with three
instruments and a measurement that takes four uninterrupted time slots.
Each instrument knows its own schedule. Can they find time to take the
measurement together?

I want to move a single reservation on one instrument. The three devices
will still have exactly five free slots in common. The measurement will
suddenly become possible.

What interests me is where the answer comes from. Can we see the machines
work it out on the wires between them? Can we explain why the answer is
right, down to the clock on which it appears? What if one machine lies?

## One extra edge

We built Pinwheel for [Jane Street’s protocol emulator competition](competition.md).
A host uploads a small program, supplies data and starts a transfer. The
[8×4 design](jane-street-8x4-entry.md#the-architecture) has two sampled
inputs, three outputs with independent enables and room for 64 instructions
of 64 bits each. A program can drive a pattern, wait for an input condition
and move bits at programmed intervals.

After freezing a layout we tried a new peripheral, an HX711 load-cell
converter. In simulation we got the right 24-bit reading and selected the
wrong gain for the next one. The converter counts clock edges after the
data. Even one extra edge can change what it does next.

You can [edit the program and try the second read](jane-street-8x4-entry.md#change-a-running-program).
Both programs run on the same gates. I like that it takes a second
measurement to tell whether the first transaction was correct.

That experience suggested a different use for the extra edge. If we get
to design both ends of a protocol, what could we compute by spending one
more clock at just the right time?

## A calendar on a wire

Call a collection of Pinwheels running programs on connected pins a
*fabric*. The first fabric I would show has just one shared wire. We
can work through its timing on paper. The proposed instrument demonstration
still needs a bench test.

Here are the calendars I would put side by side. A one means free.
Instrument C moves its reservation from slot 3 to slot 8.

```text
                    Before          After
Slot                12345678        12345678

Instrument A        11111101        11111101
Instrument B        11110111        11110111
Instrument C        11011111        11111110
All three free      11010101        11110100

Free slots              5               5
Longest run             2               4
```

Start with the count. Connect outputs 0 and 1 of each Pinwheel to a
single pulled-up wire and read it on input 0. Each output either pulls
low or releases the wire. A high means everybody released it.

Give every participant the same two words, `0x4004080420000001` and
`0x2`, a guarded stream and a halt. At the start of a slot everybody
releases the wire. One clock later, a busy instrument pulls it low on
output 0. One clock after that, everybody pulls it low on output 1
anyway. The [guard](protocols/streaming-ready.md#mechanism) waits for
the sampled low before advancing.

Assume aligned clocks, a high wire already in the sampler at startup,
data ready at each boundary and ideal wires. Number the boundary clock
zero. If the first raw low arrives at clock $t$, the two sampling stages
let the guard see it at $t+2$. The one-clock HIGH phase ends at $t+3$.
The next reservation or final halt follows at $t+4$.

```text
Somebody busy      10000     t = 1     five clocks
Everybody free     110000    t = 2     six clocks
```

For eight slots the stream costs forty clocks plus one for every common
opening. Both calendars take 45 clocks from the first reservation. Each
host can recover the count by timing its own BUSY output if it knows
when the first reservation occurred. A listener recording the wire could
reconstruct the common calendar, so this protocol offers no secrecy.

Now delay just the busy instrument’s first pull by one clock. Suppose
all the others are free. Its low coincides with the unconditional pull
at clock 2. Everybody sees `110000` and counts a free slot. **They agree
and they are wrong.**

For the second experiment I would ask how many four-slot windows are
free. A run of length five contributes two overlapping windows. In our
example the answer changes from zero to one. The fabric can use successive
stages to test neighboring slots, carrying forward whether the opening
has lasted one more slot. That costs additional devices and
wiring. I would show both traces, the extra connections and the host
traffic alongside the answer. The timer alone has already thrown away
the distinction we need.

There is a cheaper alternative worth trying first. Each instrument can
mark its own possible four-slot starts and send those five bits through
the original counter. A window works for everyone exactly when it works
locally for each instrument. This version moves work to the hosts. The
extra stages earn their keep when we want to process a live stream or
learn about several window lengths in one pass.

## Which questions can the wire answer?

The calendars illustrate a general problem. What can we infer about a
group when we choose which questions to ask each member?

Take the two words `00` and `11`. Ask which bits are always zero and
which are always one. Neither bit is fixed. All four two-bit words are
compatible with the answers. Now ask whether the two bits agree. That
single extra question rules out `01` and `10`.

There is a useful connection here to geometry. In algebraic geometry we
can start with points, find equations that vanish on them and take the
common solutions of those equations. We can do the same with a chosen
family of tests. Given examples $S$ and tests $B$, keep every point that
passes every test passed by all the examples.

$$
C_B(S) = \{y \mid \forall b\in B,\ (\forall x\in S,\ b(x)=1)\Rightarrow b(y)=1\}.
$$

This is a closure operator. It includes the original examples, grows
monotonically with them and gives the same result if applied twice.
Every finite closure operator has such a representation. Take membership
in each closed set as a test and intersect the sets containing $S$.
[Daniel Borchmann’s account of finite closures](https://iccl.inf.tu-dresden.de/w/images/f/fd/Decomposing.pdf#page=4)
explains which tests are indispensable.

Individual bit tests already distinguish every pair of words. In the
language of finite Stone duality, they generate the full Boolean algebra
of observations on the cube. Yet once we ask each question of the whole
group, we can lose the correlations between answers. **When we combine
the observations matters.**

## How much wiring is a round worth?

We studied a simple operation in a model of closure rounds. Keep 24 data
bits in twelve pairs. Set a flag if both bits of any pair are present.
Preserve the data and any flag already set.

In this model a selected bit activates all the groups it touches. On the
return pass a bit is selected if every group it touches is active. Between
rounds we can change which connections are enabled. We pay for each
distinct bit-to-group connection used anywhere in the program. Only the
24 bits and the flag persist.

In one round, consider a seed with the flag clear and exactly one member
of every pair missing. Some group touching the flag must stay inactive.
It must touch each of the twelve missing bits, since adding any one of
them must light the flag. It cannot touch any present bit. So every
choice of missing members needs a different group. That is $2^{12}$
groups with thirteen connections each. Now select all bits except one
data bit, including the flag. Keeping that bit absent requires a group
touching only it. Add 24 such private connections for a lower bound of
**53,272 connections**. Those groups suffice. Whenever no pair is complete,
choose a missing member of each pair to find a group that stays dark
while the flag is clear.

Give us twelve rounds and we can test one pair per round. Keep the 24
private groups and reuse two test groups, both touching the flag. Connect
one member of the current pair to each test group. An already lit flag
activates both groups itself. That takes just **50 connections** over
the entire program.

The arithmetic is $24 + 13 \times 2^{12}$ in one round and
$24 + 2 + 2 \times 12$ in the twelve-round construction. Ordinary gates
can test these pairs with a small AND/OR circuit. What we priced here is
the cost of doing it through shared groups. The comparison tells us why
a compiler for this model might deliberately keep rounds separate.

## Who gets to say that we are ready?

Suppose the instruments report when they are ready. We would like to
keep one unreliable source from choosing the time on its own.

Give each pair of sources a Pinwheel that waits for both arrivals.
For persistent arrivals in the allowed window, the earliest pair to
finish responds at the median arrival time, up to fixed observer latency.

$$
\min\{\max(a,b),\max(a,c),\max(b,c)\}=\operatorname{median}(a,b,c).
$$

One arbitrary arrival time cannot move the median outside the interval
between the two honest arrivals. This construction assumes separate
source wires and reliable observers. If a faulty observer can drive the
final pulse directly, that assumption suddenly matters a great deal.

Could the participants witness one another?

## Seven participants, four wires

Label the points of the Fano plane by the nonzero three-bit vectors,
written as the integers 1 through 7. A line consists of two distinct
points and their bitwise XOR. Use the four points **outside** a line as
a quorum. Two distinct lines meet in one point, so two different quorums
share exactly two participants.

With all seven lines available, a quorum can proceed precisely when the
missing participants lie on some line. In the language of closure, their
projective span has yet to fill the plane. Missing 1, 2 and 3 leaves a
quorum. Missing 1, 2 and 4 leaves none.

The full design asks each participant to drive four wires. Pinwheel has
three outputs. Select just four of the seven quorums instead.

| Wire | Omitted line | Drivers |
| --- | --- | --- |
| A | 1 2 3 | 4 5 6 7 |
| B | 1 4 5 | 2 3 6 7 |
| C | 1 6 7 | 2 3 4 5 |
| D | 2 4 6 | 1 3 5 7 |

Each participant now drives at most three wires. We give up some choices
of quorum, but every single participant is still absent from at least one.

Give the two proposed measurement times separate voting windows. An
honest device releases all its wires in its chosen window and holds them
low in the other. An abstaining device holds them low in both. A high
at the agreed sample means a quorum has voted.

Suppose one device can pull low or release each of its own wires
independently, even voting both ways. Two conflicting quorums would
share at least one honest participant, who would have to release in both
windows. And if all honest devices agree, the wire excluding the faulty
one can still rise. This is the intersection argument from
[Byzantine quorum systems](https://malkhi.com/files/byzquorums-STOC1997.pdf)
applied to a particular wiring diagram.

Imagine a local four-input OR at each receiver. Each device could then
sample the verdict twice on one pin. In the [two-sample model](../scripts/check-fano-quorums.py)
every receiver sees the same pair of bits. The six honest devices each
choose early, late or abstain. A faulty device with $d$ outputs has
$4^d$ ways to pull low or release independently at the two samples.
The table gives one device with one output, three with two and three
with three. That makes $3^6(4+3\cdot16+3\cdot64)=177{,}876$ cases.

None produces conflicting certificates. All 488 cases in which the
six honest participants vote for the same time produce that result.
Yet **156,956 cases produce no decision**. These totals count possible
configurations. They say nothing about how often a split vote occurs in
practice. We can recognize a quorum. We still need a way to decide when
there is none.

## The question I would leave on the bench

Remove the OR circuits. Connect each receiver directly to two quorum
wires. Pick any two. They share two drivers. Even if the receiver is one
of them, the other can hold both wires low forever.

For example, device 1 could listen to A and B while device 7 silences
both and holds D low too. Keep device 1’s vote fixed. Devices 2 through
5 could all approve on C, or they could split their votes so no wire
rises. Device 1 sees the same history either way. Waiting longer cannot
tell it which happened.

The overlap that protected the vote also gave one participant a way to
hide it. That rules out this direct readout. It leaves a question about
other wiring and programs.

> Can seven unchanged Pinwheels each learn the same binary decision
> despite one faulty participant, with only two sampled inputs, three
> outputs, fixed wires, pull-ups and time?

Start with a common clock, simultaneous launch and ideal digital wires.
Each honest device knows only its own proposed bit and its preloaded
program. One faulty device may choose independently on every clock
whether to pull each connected output low or release it. It cannot drive
high, change the wiring or interfere with the clock. After launch there
is no host service, external voting logic or trusted participant.

Require every honest device to record a decision locally by a fixed
deadline, even on a split vote. All honest decisions must agree. If all
honest proposals match, that bit must win. A later reader may inspect
the decisions. It cannot compute them on the devices’ behalf.

I would accept a construction with a proof or a proof that the pin budget
makes it impossible. Either would tell us something about the machine
that a longer list of supported peripherals could never settle.

For the [competition entry](jane-street-8x4-entry.md), I would finish
with the two calendars. Move one reservation. Watch the count stay at
five. Watch the first usable window appear. Then point to the wire that
carried the answer and ask what happens if somebody never lets it go.

## Evidence and further reading

From the repository root, run the [quorum checker](../scripts/check-fano-quorums.py)
with the Python standard library.

```sh
python3 -B scripts/check-fano-quorums.py
```

Expect `177876 cases, 488 unanimous, 156956 undecided`. The checker
enumerates the four wires above and checks for conflicting certificates
and blocked unanimous votes. It assumes ideal samples. It covers neither
edge timing nor the open agreement challenge.

For the counter, inspect the [instruction decoder](../scripts/streaming_ready_compile.py)
and the [sampled-ready core](../Pinwheel/Hardware/StreamingReady/Core.lean).
Follow `driven` and `nextPins` for the outputs, then `stage1`, `stage2`,
`waitReady` and the phase update in `nextRaw` for the timing. The
[HX711 program](jane-street-8x4-entry.md#change-a-running-program) has
a separate RTL demonstration.

The fabric examples here use the timing derivation, the two wiring
constructions and the finite checker. Larger calendar runs, the general
Lean study of wiring costs and exploratory RTL voting tests are separate
local work. The checks above need none of those files. A physical
seven-chip demonstration remains open.
