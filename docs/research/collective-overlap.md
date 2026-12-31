# A joint histogram from two release windows

The [phase calculation](collective-phase-accounting.md) suggests
a useful target. Recover which of two pools can meet, for every
slot in a calendar, **in aggregate**. The output is four counts,
in order both, B alone, A alone, neither. The total number g of
slots is public. A pool can meet if every member of that pool
says yes. A veto from even one member is enough. There can be
many members on either side. A source belongs to one pool.

## Comparison and predictions before testing

Keep the same [public interface](../protocols/streaming-ready.md).
Change the wiring and the programs. Give up preservation of a
previous five-way register. Use two open-drain lines and a
Pinwheel TX for each calendar. Spend **one bit per slot per
calendar**. No RX or query-dependent decisions by a host.
Require that an external observer who knows no calendar can
decode the four counts from two BUSY falls. Charge the two
lines, two observers, two completion connections, individual
ports, local computation, launch, stop time, nonuniform clocks
and any skew correction. Compare with

* sampling both wires with an ordinary host and adding locally,
* the [one-wire codes](collective-histogram.md) which can
  preserve the register,
* separate counts, a one-wire pair of frequency counters, and
  transmitting calendars to a collector,
* the information bound for **any** two terminal timestamps
  on a fixed grid, with no other information about the inputs.

Do not presume an elapsed-time improvement over just reading
the two bits. The question is how little other work is needed
to turn the inputs into a count, whether we can attain the
right dependence on g, what fits in one actual transfer, and
how much synchronization the construction costs.

### Trial program

Take an integer m ≥ 3. Two ordinary guards C,E wait repeatedly
for A alone or B alone respectively. They resume testing every
p clocks following each successful raw test. Give the transmitters
a common period P = pm. Number the clocks of a cell 0 to P−1.
On an affirmative slot release A on [0,P−1−r) and B on
[l,P−1). Each negative input sinks throughout. Use the TX
output tied to an additional sink asserted during the unwanted
part of each cell. Both lines sink at the parked boundary.

Try p=4, l=3, r=2 first with synchronous launches. For the
second run try p=5, l=4, r=2 with each source's first TX
packet and subsequent offers delayed by either zero or one
tick, independently, after simultaneous START. Keep the
delays fixed per source. Both use one clock domain. Check
that every cell works after every predecessor, including
different last cells and the change into the readout.

| Accepted pools | C matches | E matches |
|---|---:|---:|
| Both | 1 | 1 |
| B alone | 0 | m−1 |
| A alone | m | 0 |
| Neither | 0 | 0 |

Write the counts as (h,b,a,z). Then C = ma + h and
E = (m−1)b + h. In particular the joint count h is
known modulo both m and m−1. Look for an exact decoder
and for collisions at g = m(m−1). Try to improve this
threshold allowing all four nonnegative pairs with
the **same** channel maxima. Compare with additional
passes when the input population is too large.

### Returning both counters without another data word

Use budgets L = mg+1 and R = (m−1)g+1. Each observer has
a single stream and a halt. At halt its idle pin goes low.
One B transmitter doubles as the reader. In two drive-waits
after its stream it first holds B low until C stops, then
holds A low until E stops. All other transmitters release at
halt. Choosing a B member for this job should keep B low
without a gap at the handoff even if that member arrives
a clock late. Try the opposite assignment as a control.

With LOW=1 on the observers use HIGH=p−3. Tentatively expect
a match at raw time t to finish a last cell on post-edge
t+p, counting both sampler clocks and fetch. Let T denote
the nominal raw boundary immediately after g complete cells,
338+Pg relative to START. Test the predictions

    c = T + latest A delay + p(L − C)
    e = c + 5 + p(R − E).

Round down the first difference to absorb one tick of skew.
Also predict the response to added feedback delay. Include
a negative timing control with an incorrect decoded result
despite successful commands. At a minimum enforce that no
counter runs out before T.

### Resources

Use [the same local limits](collective-protocols.md#initial-allocation).
One local search at a time. Reserve 20 minutes of single-thread
host search, at most 1,950,000 live records and 100 million
raw symbol clocks for these designs. Check the algebra and
the repeated-guard recurrence separately in Lean. Test exact
charges, the alias and timing limits on a separate host
model. For source-only public pilots allocate at most 25
million chip edges including a large calendar if practical.
Use fresh attempt names in `build/collective/`. Log any
discrepancy before revising a test. Record the exact selection,
bound and any additional costs before RTL or gate runs.
No board or fabrication claim.

## A stronger target before the first tests

A *short* overlap could nearly double the distinguishable
population at a given match budget. Try two axes of strengths
m and n. Keep A alone at (m,0), B alone at (0,n), neither
at (0,0), but change both to (m−j,n−j). Take p=4, and use

    l = 4(m−j)−2,  r = 4(n−j)−2,  overlap = 4j
    P = l + overlap + r + 1,   1 ≤ j < min(m,n).

The caps should tolerate the same one-clock delay as before.
Calibrate at m=33, n=32, j=1. The predicted charge collision
has difference (mn, −m(n−1), −n(m−1), mn−m−n).
Check the first lost histogram at **2,047** even though
the simple residue decoder wraps at 1,056. The ready
interface's credit limits intervene earlier, at g=1,986.

Test a converse allowing **any four pairs of nonnegative
integer charges** with the charge for a slot depending
only on its bin, not its position, neighbours, sender
identity or current machine state. Only the two sums and
known parameters reach the decoder. At g≥1,986 a repeated
bin can spend at most 32 per counter, even allowing all
65,535 matches. Form the four signed triangle determinants.
They give an integer relation preserving both sums and g.
Try to bound its positive mass by 1,985 after removing
common factors. The sum of two entries can reach 2×32²,
but getting close to that maximum should force an axis
to be binary with an avoidable common factor of 32.
Treat zero rank and collinearity separately. If correct,
this would bound any four points in the square for this
application, irrespective of how the charges are realized.
The exclusion would not cover extra final phase information,
history-dependent charges, adaptive tests or extra outputs.

## Exact capacity of two additive charges

**1,985 positions** is the largest population for which any
such pair of 16-bit counters can recover every four-bin
histogram. Here the counters sum fixed nonnegative costs
of the four outcomes. The result allows a different table
for each public g and any final decoding computation. This
is a theorem about the information at readout. The circuit
has additional obligations, including getting from the
wire levels to the charges and actually reporting them.

### The general square

For k ≥ 3 the exact criterion for a successful assignment
from the integer square [0,k]² is

    g < k² + (k−1)².

1. The [kernel criterion](../../Pinwheel/Collective/HistogramKernel.lean)
   uses all integer differences v that preserve g and both
   sums. The positive entries of any nonzero v and the
   magnitudes of its negative entries make indistinguishable
   histograms. Pad both equally to any larger size. Conversely
   a collision at g yields such a v of positive mass at most g.
2. If either coordinate only ever takes values 0 and k,
   relabel them 1 and 2. This [normalization](../../Pinwheel/Collective/HistogramSquare.lean)
   preserves decodability since g is known. Now each axis
   has at least one point with an interior coordinate.
3. Take the three rows of the four-column matrix to be
   ones, C and E. Its four signed 3-by-3 minors give a
   [relation](../../Pinwheel/Collective/HistogramCofactor.lean).
   The positive mass equals the largest subset sum.
   Each single entry is a signed double area of a triangle,
   of magnitude at most k². Each sum of two entries is a
   determinant of two **disjoint** point differences.
   Each axis puts at least one of the two differences at
   most k−1 in magnitude. Thus the two products together
   are bounded by the larger of 2k(k−1) and k²+(k−1)².
   The [area proof](../../Pinwheel/Collective/HistogramArea.lean)
   also bounds the negative sums, covering the triples.
4. If all four minors vanish, replace first one axis and
   then the other by (1,0,0,0). Either new relation also
   preserves both original sums, by alternating the rows
   of the determinant. If these too vanish, B alone and
   A alone have identical bills.
5. The bound is [attained](../../Pinwheel/Collective/HistogramCapacity.lean).
   In bin order (h,b,a,z) take C = (k,0,k−1,0) and
   E = (k−1,k,0,0). Any indistinguishable difference has
   h+z = (k²+(k−1)²)(z−h). Below threshold this forces
   h=z=0 and then a=b=0. This extremal example concerns
   abstract prices. It may spend more C on both than on
   A alone.

### The transfer bound

At g=1,986 or above, even one bin priced at 33 could cost
65,538 or more. Thus k≤32 suffices for the exclusion. The
square law already forces a collision at 32²+31² = 1,985
for any such table.

Use the slightly larger maximum 33 at **g=1,985**. The
[exclusive construction](../../Pinwheel/Collective/HistogramOverlap.lean)
with n=32, m=n+1 and j=1 satisfies the budget even with
one credit left over on each guard. More generally it has

    C = n h + (n+1)a
    E = (n−1)h + n b.

The theorem `overlapExact` gives the strict limit
g < 2n²−1. For n=32 the first charge alias occurs at 2,047.
The histograms (1,056,0,0,991) and (0,1,023,1,024,0)
are indistinguishable. Neither the algebraic alias nor
the proof that no larger population fits requires an
over-budget hardware run. See `single` for necessity
and sufficiency with both 16-bit limits.

## What the two numbers say directly

There is no need to search the possible histograms or to
choose between two answers after reduction modulo 1,056.
Put M = 2n²−1 and calculate one signed number

    D = 2n E − 2(n−1) C = M(b−a) + (b+a).

Use Euclidean division by M, with nonnegative remainder
also when D is negative. Below the alias the remainder
is exactly the number of slots where the pools disagree.
The quotient is exactly the advantage of pool B in
available slots. Thus, writing (q,r) for quotient and
remainder,

    b = (r+q)/2,    a = (r−q)/2
    h = C−E + nb − (n+1)a,    z = g−h−r.

[HistogramDecode](../../Pinwheel/Collective/HistogramDecode.lean)
also proves that if the reported clocks obey the proposed
stop equations, subtracting the known intervals and taking
integer quotients by p suffices. Two independent nonnegative
additive errors below p, one in each **interval**, disappear
in these divisions. This hypothesis on intervals does not
give the same tolerance on the three individual timestamps.

## A return path on the ready engine

For j=1, m=n+1 the period is 8n−3. Pool A uses LOW=4n+2
and HIGH=4n−6 with its additional sink on HIGH. Pool B
uses LOW=4n−2 and HIGH=4n−2 with its additional sink on
LOW. In particular n=32 gives (130,122) and (126,126).
Tie outputs 0 and 1 to the corresponding pool's wire.
Enable TX in open-drain mode on output 0. Park both at
low, using the base enable on output 0 for A and on
output 1 for B. Each host must keep its TX queue supplied.

In a given pool suppose all members launch at delays zero
or one and retain their delays. Let a₀, a₁, b₀, b₁ be
the extrema in A and B, earliest first. Count from the
earliest *allowed* launch in each period. An affirmative
joint slot has these release intervals

    A  [a₁,       4n+2+a₀)
    B  [4n−2+b₁,  8n−4+b₀).

Otherwise the corresponding line is low. The guard on
each side sees the exclusive portion of its release.
[HistogramWindow](../../Pinwheel/Collective/HistogramWindow.lean)
uses [raw guard pulses](../../Pinwheel/Collective/HistogramPulse.lean)
to show that C leaves every period eligible. E can have
**two clocks of recovery left**. Its earliest next opportunity
is at least six clocks into the next period. Thus the
[slot lemma composes](../../Pinwheel/Collective/HistogramCalendar.lean)
without a spacer.

Connect input 0 of both observers to A and input 1 to B.
Both observer cells have LOW=HIGH=1. The high phase sinks
an unconnected output 0. Their **idle** outputs sink pin 1,
wired individually back to inputs 0 and 1 of the reader
(C and E respectively). The reader is one of the B senders.
Its first drive-wait uses output 1 to hold B low until C
goes idle. Its second uses a separate output 2 on A until
E goes idle. Then it halts. All TX images release at idle.

[HistogramScan](../../Pinwheel/Collective/HistogramScan.lean)
proves `Run.histogram` for any n≥2 in the length model
and `Run.full` for n=32 and g≤1,985. Given the stated
joint waveforms, the Ready states at the first slot, the
reader at its first wait fetch at the end and the stated
[wiring through halt](../../Pinwheel/Collective/HistogramBus.lean),
these are actual Ready engine events in the theorem. If T
is the public end of the data periods and L,R are the
posted credits,

    c = T + a₁ + 4(L−C)
    e = c + 5 + 4(R−E)
    reader halt = e + 4 ≤ T + 10 + 4(L+R).

The [feedback proof](../../Pinwheel/Collective/HistogramLink.lean)
uses only earlier samples of a completion signal to keep
the reader in its wait until the next required pulse.
[HistogramReply](../../Pinwheel/Collective/HistogramReply.lean)
joins the two waits without assuming either completion time.
The timing hypothesis allows the reader itself to be a
clock late. The B boundary covers the late entry to the
first wait. The reader need not be an independent device.

At this step the hypotheses still include the TX waveforms,
observer launch, reader's first fetch, ordinary host service
and ideal nets. The theorem does not manufacture those
assumptions from a serial command stream. The public
tests below are a separate obligation.

### Starting from private calendars

The [board theorem](../../Pinwheel/Collective/HistogramBoard.lean)
`Board.full` now discharges the waveform, observer launch and
handoff conditions above. Its indexed families may have
arbitrary nonzero sizes. B includes a distinguished reader.
Supply the installed rows, one accepted START per device at
the same **engine** edge f and the ideal net equations.
Fix a public first possible TX drive t ≥ f+3. For each
member with delay d ∈ {0,1} require

* no successful reservation before t+d−1,
* at t+d−1+Pj, the prefix through bit j has already
  been accepted in order, for 0 ≤ j < g.

The [service condition](../../Pinwheel/Collective/HistogramLaunch.lean)
reads the actual bit ledger on each reservation. It allows
refills. A missing bit is a failed hypothesis. Assume no
restart of the ordinary senders after their final fetch.
The two parts of each [sender cell](../../Pinwheel/Collective/HistogramOffer.lean)
are low and high phases, with a third, single parked clock.
The [stream proof](../../Pinwheel/Collective/HistogramVoter.lean)
derives all three drives. At f+2 even the late members
already sink their respective lines. The first eligible
raw tests therefore cost nothing before t.

The [pool proof](../../Pinwheel/Collective/HistogramPool.lean)
relates each aggregate slot to unanimous **private** bits,
including the special member of B. It uses only the two
extreme delays within each group. The reader has both
pins 0 and 1 on B throughout and pin 2 on A, including
during readout. No switch is needed in the wiring.
`Board.run` applies to all 2 ≤ n ≤ 63. Specializing at
32 and up to 1,985 slots yields both 16-bit bounds,
both falls, the reader halt and the decoded histogram.

This is still conditional on successful service. It proves
neither that a particular sequence of serial packets
establishes the hypotheses nor that any physical group
will have the required synchronization.

### Stress cases for the first replay

At n=32 and g=1,985 try the following ballots. Put the
992 A-only slots first in the second case and the B-only
slots next. Align the initial joint slots in the first
case to change exactly one local bit per changed slot.

| Both | B | A | Neither | C | E |
|---:|---:|---:|---:|---:|---:|
| 1,023 | 0 | 0 | 962 | 32,736 | 31,713 |
| 0 | 991 | 992 | 2 | 32,736 | 31,712 |

They differ on 1,983 slots. Predict **the same C fall and
only four clocks' difference in E**. Delaying the C signal
to the reader by four ticks in the first case could even
substitute the second histogram. Test the last safe delay
and first silent error at least on a small case. For n=2
and g=3 compare three joint slots to one B and two A.
Another predicted failure at this size has B first, then
A twice. Delay A by one tick and give A the reader job.
At T it may leave the B line open for a tick before
starting the first wait. This could count one extra B and
make the pools look perfectly aligned. Use the identical
delay with a B reader as a positive control.

Test both initial rhythms, the new short overlap, multiple
members per pool, all four outcomes, a single private edit,
TX replenishment and a near-capacity pair. Keep host decisions
fixed. Verify guard pulses against independent raw intervals.
Record both nominal and measured stop times, full script and
traffic sizes, and changed replies. Stay within the budgets
above. Cold uploads use the existing separate per-port resets,
then the scripted digital run uses a common origin.

## How expensive is using time as the answer?

At g=1,985 there are **1,307,501,636** possible answers.
[Three separators](../../Pinwheel/Collective/HistogramAlphabet.lean)
count them. In general let

    N = (g+1)(g+2)(g+3)/6.

Two arbitrary 16-bit values admit g up to **2,951**. There
are 4,291,795,704 answers there and 4,296,157,285 at
g=2,952. The additive model's 1,985 limit leaves room
for a more powerful program, if it can encode the
distribution in a different way. It is useful to distinguish
this question from the number of bits returned.

For the fixed charges, the four vectors form a generalized
Sidon set of order g. Equal sums of g elements, with
repetition, must have equal multiplicities. This connects
the question to [Kovačević and Tan on packing simplices](https://arxiv.org/abs/1610.01341).
Their size parameter is the order of a finite Abelian
group. Our square theorem bounds the **per-slot integer
coordinates** with no wraparound. No priority claim.

### How much can clever coding save on readout?

Suppose a result must be recognizable from two integer
dates in [0,T), first strictly before second. Give an
adversary the right to delay **each** independently by
0 through b−1 ticks. Require all dates in range and in
order even after these delays. Alternatively send two
successive nonnegative intervals with independent such
delays, requiring the two lengths plus two to fit in T
even in the worst case. The extra two count a tick per
reported interval. These are different error channels.
They have exactly the [same capacity](../../Pinwheel/Collective/HistogramHorizon.lean)

    N ≤ M(M−1)/2,    M = floor(T/b).

* For dates x and y, take their quotients by b. They give
  a strictly ordered pair of distinct blocks among M.
  Even if x is in the middle of a block, its last tick
  can be observed. A common block pair means a common
  possible report.
* For lengths x,y the quotients i,j instead give the block
  pair (i,i+1+j) in the same triangle.
* In either case choose a different such pair for each
  answer. Use just the first tick of each selected block
  for dates, or bi,bj for lengths. Rounding down removes
  all allowed delay. This proves sufficiency for a sender
  already knowing the answer. It assigns no cost to finding
  that answer or storing the coding table.

[HistogramCost](../../Pinwheel/Collective/HistogramCost.lean)
checks every histogram can occur in a calendar. An encoder
may use the entire ordered calendar or any interaction.
The decoder sees no private bits, other timing or additional
events. With b=1 and g=1,985 even ideal ordered dates need
**51,138** ticks. Without the order requirement the square
bound on the number of dates per channel is **36,160**.
These are restrictions on *what is visible*. A receiver
sampling both levels every tick has a different alphabet.

For the overlap program use lengths 4(L−C−1), 4(R−E−1).
To get them from the observed dates subtract T₀+4 from c
and c+9 from e, where T₀ is the common end of data.
Skew of A adds to the first. Delay before the switch adds
to the second. The decoder still works for any two such
additions from 0 through 3. This is an arithmetic claim
about intervals. Under the ideal board theorem the first
addition is 0 or 1 and the second is zero.

At b=4 the exact minimum range is **204,552** ticks. The
construction uses at most **516,108**, including room for
the errors, or 2.53 times that minimum rounded up. This
comparison is for the two reported intervals alone.
The data pass costs another 502,205 ticks. There is
also launch, a fixed handoff offset, halt and host
service. For the least n ≥ 2 with g < 2n²−1, both
the range and the pass grow as g to the 3/2 power,
matching the exponent required by two dates. The
growth comparison allows wider counters and durations.
It is not a speed comparison with packet collection.

## Timing measurements at the public pins

[The executable test](../../scripts/collective/overlap_pins.py)
uses the shared simultaneous Lean driver. It reconstructs
all nets and compares the complete raw inputs and observer
pin traces with a [separate clock model](../../scripts/collective/overlap.py).
The latter builds both wires from the private bits and
applies the refractory period to successive matches.
Only the two BUSY times, public parameters and time origin
are used for decoding. The check against the private
calendars happens separately.

| Source measurement | Panel 0 | Panel 1 | Scale 0 | Scale 1 |
| --- | ---: | ---: | ---: | ---: |
| Slots | 66 | 66 | 1,985 | 1,985 |
| Members of A and B | 16+16 | 16+16 | 1+1 | 1+1 |
| Votes accepted in total | 2,112 | 2,112 | 3,970 | 3,970 |
| End of nominal slots | 3,308 | 3,308 | 502,543 | 502,543 |
| C BUSY fall | 4,305 | 4,281 | 633,623 | 633,623 |
| E BUSY fall | 5,150 | 5,130 | 760,860 | 760,864 |
| Reader halt | 5,154 | 5,134 | 760,864 | 760,868 |
| Both, B, A, neither | 17 17 16 16 | 18 16 16 16 | 1023 0 0 962 | 0 991 992 2 |
| Wall ticks through release | 8,238 | 8,238 | 1,020,141 | 1,020,141 |

Dates are relative to the common origin **after** independent
cold uploads. The wall totals include the longest of those
uploads (1,226 ticks). Every board uses two extra devices
beyond the members, two data lines and two marker returns.
Each member uses a two-word image except the reader, which
uses four. Each observer uses two. One host port per chip,
64 EXCHANGE64 commands per case in this table, no RX.

* Panel, n=6. Every second voter launches a clock late.
  Chip 0 changes just the last data bit in its second
  TX packet at 3,121, withdrawing the sole veto in A.
  All 132 runtime replies match. 236 host commands
  including installation, 58,012 aggregate transaction
  ticks. Joint slots increase by one. The first fall
  moves 24 clocks earlier and the second only 20, as
  the extra joint slot costs E one less match.
* Scale, n=32. The two cases in the [stress test](#stress-cases-for-the-first-replay)
  change 1,983 payload bits in 32 packets. No other
  request fields except checksums change. Dates and
  programs stay fixed. All 72 runtime replies match.
  86 host commands including installation, 21,262
  aggregate transaction ticks. The same first fall
  and four clocks of separation at the second were
  sufficient to distinguish **1,023 common slots from
  none**.

[The tests](../../test/test_collective_overlap.py) also
include one cell at each joint outcome, all two-slot
ballots for two members on each side at all 16 fixed
skews under each of two layouts, both algebraic
alias thresholds for small instances, all encodable
n of the tested families and checks of the packet
comparison. The public pilots exercise the initial
long overlap at both strides and the short one at
stride four.

### Two silent errors

With three slots and n=2, a B slot followed by two A
slots gives the pair of dates (17,42) after nominal
end. Delay A by one tick as before, but move the
reader function from B to A. The clocks become
(17,38). The extra B credit makes all three slots
look common. Conversely put a three-tick delay on
the return of C when all three really are common.
The result from (16,40) remains correct. Add only
one more tick, obtaining (16,41), and the output is
now zero common, one B and two A. All commands
succeed in both comparisons.

### Replay decision

After the [first checker failure](journal.md#first-overlap-tests-december-31)
and correction, select all 15 cases. The source digest
is `9759438fc1d7439f8111bfdabc9f0f1680a41b685ccddc0a1deed49671af7c33`.
Allow 8.8 million chip edges per RTL and guard-03
functional model plus the two source generations
needed by this runner. Run the gate cases only following
success on RTL. One active simulation, up to four
simulator processes, following the [usual rules](collective-protocols.md#replay).
Require agreement with the individual pilot reports
except partitioning and run mode. Replay with

```text
--suite overlap_small --suite overlap_controls --suite overlap_panel --suite overlap_scale
```

### Outcome

All 15 sessions agreed at clean `7d38e327`. The
8,766,018 chip edges per model reproduce the pilot
digest. RTL and guard-03 functional gate reports
are byte identical. For each session the fields also
match the original source-only report, excluding mode
and partition information. This includes **both**
silent wrong answers. See [the local receipt](journal.md#overlap-replay-december-31).
There is no clock-rate or board claim.
