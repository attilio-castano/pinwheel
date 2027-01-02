# A reply can be a new appointment

January 2. Follow the
[paired coverage proof](collective-cover.md#the-wire-can-check-an-unnamed-set-of-dates)
at `2bdcc6de` into the question that started
[consolidation](collective-language.md). What,
exactly, can one answer do before a host reads it?

## Try to close the loop with one rule

Give a site a set of earlier replies on a wire.
Each reply is a pulse at a numbered time. Wait
for the **first missing number**, and put a pulse
at that number on the next wire. Times on the
second wire have a fixed offset from those on the
first. This is the minimum excluded value, written
mex. No reply at zero gives zero. Replies at 2, 0,
1, 0 give 3. The site need never form the number
as a bit string. Can the extra work be just one
ordinary guard, one pulse instruction and HALT?

A natural example is [first-fit coloring](https://arxiv.org/pdf/1606.05480#page=2)
with numbers starting at zero. Each job takes the
first time not used by its earlier neighbors.
The question is whether a **single** site can
compute that rule for arbitrary degree in the
model, start the next job immediately, and avoid
a new scan of the whole palette at each level.
Also try starting with dates computed in another
language, especially the final credits of a
[Flow program](collective-cover.md). We need
a real handoff, and an account of which ordering
of tasks it supports. A single source's distinct
output pins, the number of separate input nets
and any timing signals must be costed.

## What should be true?

1. When consecutive pulses overlap, does the first
   hole occur at the intended number even with
   unequal delays? Test for a bound closed under
   composition, including fan-out and the first
   missing number being zero. Try it without a
   sampling signal. Then with one. Look for
   accumulation of timing errors or retiming.
2. Fix a common origin after the normal offset per
   stage. A late change cannot affect an earlier
   answer. Conjecture that on finite sets of dates
   this is the **only** restriction on finite
   acyclic compositions of mex. The clock here
   supplies an origin. Compare with
   [Smith's space-time algebra, p. 3](https://arxiv.org/pdf/2001.04242#page=3)
   which also asks for translation invariance.
   We allow dates relative to the schedule and
   will charge for any extra wait. Do not assume
   an unbounded algebraic operation fits on a chip.
3. Try a construction from tests of individual dates.
   Including all earlier constants in a query lets
   us ask for the absence of date k. Can every needed
   test be moved to a later date? Can we reconstruct
   a whole answer while keeping higher dates from
   interfering? Seek the minimum worst-case number
   of inputs per gate and any temporary dates above
   the output range. Try delaying the entire output
   alphabet. Find the least delay that suffices for
   an arbitrary prescribed table.
4. Seek examples where a network computes directly
   and costs less than a table compiler, workload
   transfer or repeated polling. Include an
   alternative with a processor that knows the
   whole problem already. Distinguish one-time
   placement, simultaneous control, RX, release
   and sensitivity to delays. Keep a failing test
   of the closed-loop assumption.

## Comparison

Use the [same small comparison limits](collective-language.md#comparison-contract),
one proof thread during the calendar replay,
and the existing mixed-installation bank after
it finishes. Start with Lean at the level of
intervals and date functions. Then test the
composition against a compiler, raw contacts and
actual packet schedules. Document the connected
replay decision separately before any larger run.
All clocks, delays, release and loading schedules
in this study are digital assumptions. No change
to the candidate or the running driver.

## Error follows the answer

[The first gap](../../Pinwheel/Collective/FlowDateFirst.lean)
gives an especially simple composition law. Take P
ticks between dates, maximum displacement D with
2D < P and pulses P+D ticks wide. Number relative
to a common start. Arm a listener at D. Its first
open sample is at

    Pk + D + z,          0 ≤ z ≤ D

where k is the first missing number. Write the new
pulse after a fixed response time H. The next layer
can use the same parameters, with origin advanced
by D+H. An alternative uses pulses P ticks wide and
polls once every P ticks at phase P−1. For D < P
that version gives the exact date with no remaining
displacement. The polling signal has to reach the
listener.

### Which wire delay matters?

[Line.inheritDelay](../../Pinwheel/Collective/FlowDateDelay.lean)
identifies z exactly. When k is zero, z is zero.
Otherwise it is the **largest displacement among
pulses at date k−1**. Every earlier date has ended
by Pk+D. No later date can begin until after the
latest possible opening. The predecessor's last
pulse covers the entire remaining delay. Even a
very late wire carrying date k+1 cannot hurt.
This proof only bounds the dates below k.

Suppose initial pulses are late by at most b ticks.
Each subsequent connection can add any delay from
zero to e ticks. The following invariant is closed
under composition.

    A pulse at date j is late by at most b + ej.

A child at date j can reach a receiver by b+e(j+1).
Only children with j < k matter, so we need
b+ek ≤ D. A zero result resets the uncertainty.
The induction counts **increasing dates**, even
on a path much longer than the number of dates.
One missed zero or an extra early transition would
invalidate it.

[Date.safe and Date.extend](../../Pinwheel/Collective/FlowDateWire.lean)
prove this invariant for finite derivations with
arbitrary branching. A gate with r inputs cannot
answer above r ([Date.bound](../../Pinwheel/Collective/FlowDateMex.lean)).
Hence b+er ≤ D is sufficient before knowing any
answers. Every legal input family gives a first
opening within the output bound. For example P=12,
D=5, b=1 and e=1 permit arbitrary depth with
fan-in four. This says nothing about the number
of outputs on a device. It assumes intervals of
fixed width translated as a whole, no early edges,
and alignment of all incoming wires to the same
local origin. A differently delayed rise and fall
needs another analysis. The level offset and
physical cost of alignment still count.

Local `flow-proof-299..302`, standard axioms. This
proof is at the pulse interface. Next test it at
the instruction boundary.

## One ordinary guard becomes a date gate

Use these three rows. Commit with all pads released
at idle. All driven levels are low. For pulse width
W from four to 259 inclusive, choose any output
mask M. Using one pad per separate destination
gives at most three destinations. Sending several
copies of the same answer to the **same** net
would be redundant.

| PC | Row | Operands |
| ---: | --- | --- |
| 0 | guarded stream | No TX or RX, low and high one tick, no outputs, wait without limit for input 0 high |
| 1 | pulse | Same M in both phases, low one tick, high W−3 ticks |
| 2 | halt | release |

Start for one credit. Let f be the accepted
START edge, with fetch at f+1. The
[first raw test](../../Pinwheel/Collective/FlowDatePoll.lean)
is at f+2. If the first opening is at t, the
sampler supplies that bit two ticks later. The
stream goes to fetch at t+4. The
[pulse](../../Pinwheel/Collective/FlowDatePulse.lean)
begins at t+5 and occupies exactly W ticks.
This counts both fetch boundaries. The device
is still busy on its last pulse tick. The
[next state](../../Pinwheel/Collective/FlowDateSend.lean)
is parked with all drives released.

Thus with W=P+D the next stage begins just **D+5**
ticks later. It may begin its own search while the
first stage is still searching. For a layered
network with h such stages, last date at most M₀
everywhere and uncertainty at most D, time from
the first input origin to the end of all pulses
is at most

    h(D+5) + P M₀ + D + W.

This assumes all inputs to each stage arrive from
the immediately preceding one. Edges skipping
levels need alignment. This is a computation
interval. Boot, entry to the first stage, output
decoding and release require separate accounting.

## From a program to a new pulse

[Signal.publish](../../Pinwheel/Collective/FlowDatePublish.lean)
works for **any** split word with the existing
`Duplex.Given` prefix. Replace the selected
detector's HALT by the pulse and HALT. Keep its
original stream, and drive only output 1 during
the pulse. During [drain](../../Pinwheel/Collective/FlowDateDrain.lean)
the detector line remains on output 0. Output 1
stays released until five ticks after the last
raw match. If E is the start of the detector
drain, N the program length and B its detector
bill, output 1 starts at

    E + 5 + 12 (N − B).

[Signal.bridge](../../Pinwheel/Collective/FlowDateBridge.lean)
connects those pins to another gate. Select any
group of these detectors. Write N−B = m+j on
each, with m common and j the desired date.
Give the receiving gate a local origin E+5+12m.
The shift m is important. For n final grant
slots after one uncharged load slot, set m=1.
Starting one date too early would find a spurious
gap at zero.

Connect the selected pins to input 0. An active
pulse on **any** one pulls the input low. The
[composition rule](../../Pinwheel/Collective/FlowDateLine.lean)
permits independent delays up to D, with 2D < 12.
Start the guard so that f+2 is the new origin plus
D. It emits a pulse with exactly the mex label and
the same contract for the next gate. No intermediate
reads. The proof uses input contacts during the
original word, drain levels, the passive connection
with the stated fixed delays, fetch after START,
the installed rows and no unexpected restart.
It does not derive those premises from a serialized
host program or routed chip. Local
`flow-proof-303..309`, standard axioms.

## A complete language of dates

Start from a finite list v of available dates.
Each is a function on the same set X of possible
situations. X need not be finite. Arbitrary
correlations are fine. A gate combines a finite
list of earlier results by mex. The empty gate
has value zero. We supply no other constants,
no table decoder and no jumps.

[Date.complete](../../Pinwheel/Collective/FlowDateMask.lean)
answers the expressiveness question. Suppose
the requested output F has values from 0 through
M inclusive. The following are equivalent.

1. F can be made with the gates above.
2. If F(x) = k and two situations x and y give the
   same observations through date k, then F(y) = k.
3. F can be made with at most M+1 inputs at every gate.

An observation through k names all inputs that
arrived and their exact dates up to and including
k. Anything later still looks absent. The condition
applies after accounting for the **fixed per-layer
offset**. It concerns date labels, with any
synchronization and routing costs still to be paid.

### A recipe for another protocol

The necessity proof is local. To answer k one
must see all earlier dates and miss k, so all
the relevant inputs are visible by k. This
condition is preserved by substitution. For
sufficiency, build from the following rules.

* Make k with one gate fed by constants 0 through
  k−1. Recursion stops at zero.
* [Fill dates below k](../../Pinwheel/Collective/FlowDateTerm.lean).
  Now a gate answers k exactly when none of the
  other inputs answers k. Using two additional
  inputs implements Boolean NOR at that date.
  With one additional input the answer is k+1
  exactly when that input was k. This moves any
  test forward a date.
* [Use the finite tests](../../Pinwheel/Collective/FlowDateTruth.lean).
  At each k below M, move all earlier observations
  to k and compute the truth value of F=k. This
  uses at most k+2 inputs per gate. The Lean proof
  splits the observations into true and false cases
  and works even when some combinations cannot occur.
* [Publish only the desired dates](../../Pinwheel/Collective/FlowDateMask.lean).
  For each k below M, feed that test to a gate
  with every constant below M **except** k. If
  F=k, the test supplies k and this gate returns M.
  Otherwise it returns k. Take the mex of those M
  results. If F<M it is exactly the missing k.
  If F=M nothing is diverted and all M early dates
  are present.

This is a finite construction. A general Boolean
table may be extremely expensive and the same
subexpression may be needed in many places.
Do not use the recipe to price an application
before trying its direct date expression.
Local `flow-proof-310..312`, standard axioms.

### A gate has to be allowed to run late

For any M > 0 the worst-case fan-in M+1 is exact.
Even at unlimited fan-in, giving every gate a
deadline at date M is insufficient. Put k=M−1.
Consider only these three situations.

| Situation | First | Second | Wanted |
| --- | ---: | ---: | ---: |
| Middle | M | M | k |
| Left | k | M | M |
| Right | M | k | M |

Every difference is already visible at k.
[Date.small, Date.high and Date.attainable](../../Pinwheel/Collective/FlowDateCorner.lean)
prove both lower bounds and attainability.
If all dates stay ≤ M, every intermediate answer
must agree with the middle answer on at least
one of the sides. This is true at the inputs.
A date below k must be constant by causality.

Suppose the property first fails at a gate. If
it returns M in the middle, some child supplies
k there. That child supplies k on at least one
side too, excluding the required k on that side.
If it returns k in the middle, it must return M
on each side. A child that supplies k on the left
cannot do so in the middle. Its middle answer must
be M, so it must send M on the right as well.
But a gate receiving M cannot return M. This
proves the invariant. Every gate of fan-in ≤ M
automatically meets the too-early deadline.

The obstruction is a **temporary date**. It
applies even when delays, logic and copies are
free within the term language. One extra date
always suffices on inputs also bounded by M.

### The exact price of waiting for the future

Ask for F(x)+d and interpret the output against
an origin d dates later. Let I(x,y) be the first
date on which any input distinguishes x from y.
For a changed input g, the contribution to that
minimum is the earlier of g(x) and g(y). For
pairs needing different answers the exact test is

    I(x,y) ≤ d + min(F(x), F(y)).

[Date.wait](../../Pinwheel/Collective/FlowDateWait.lean)
proves both directions. Hence the least d for
a finite table is the largest positive deficit,
zero when there is none. A required pair with
no distinguishing input is impossible. With
inputs ≤ N, N−1 dates always suffice for N
positive and the task determined by its inputs.
The two alternatives N−1 and N on a single
input, to be reported as 0 and 1, require
that entire delay.

This is the price of shifting the whole output
in the **date language**. It does not optimize
the per-level latency, number of levels, physical
width or service. The construction can use
fan-in d+M+1. One should also try a different
presentation of the data, for instance changing
which alternative arrives first. Local
`flow-proof-313..314`, standard axioms.

## A compiler to try

Build the direct expressions first. Use fixed dates,
named input dates and the one gate. Use the existing
guarded stream count to install a named input. With
one automatic match per P ticks and k+1 matches,
a source should send its pulse at date k. Verify
the predicted first tick and final fetch. Count
the value in START even if there are zero data TX
bits. End with one active-low equality sample by
a scheduled receiver and verify when the final
wire delay changes that bit.

Try aligning expressions from the output backwards.
Give every physical producer up to three distinct
output nets. Copies of a gate can share the same
input net. Count every copy, including any repeated
placement of a private input. For earlier Flow
detectors, accept only wiring that can use their
actual outputs. Preserve a counterexample to
numerical reuse of a signal at a physically
incompatible stage. Compare an input-dependent
schedule with fixed alignment and direct host
evaluation of the same function.

Implement the table construction independently.
Compare its minimum delay with direct grouping by
observable prefixes. Exhaust small tables, including
partial and correlated ones, and time checks on
direct expressions. Include an all-date
permutation check, a cascade of first-fit decisions
and a handoff from a different language. Use
[the same comparison budget](collective-language.md#comparison-contract).
Enumerate all delays on small cases. For larger
graphs use worst cases, check the analytic bounds
and keep changes to exactly one command field
when possible. Test missing, extra and shifted
pulses. Compare to a scan per level, messages
with the local input, and a processor that knows
all inputs. Try reducing the number of gates,
ports and host transactions within the same
observation contract. A packet replay will have
its own decision.

## Put the inputs in START and the answer in RX

[Signal.source](../../Pinwheel/Collective/FlowDateSource.lean)
uses an always-matching stream with LOW P−3 and
HIGH one. Its guarded cell takes P clocks. From
accepted START at f with k+1 credits, the pulse
begins at

    f + P + 3 + Pk

for any representable count and period (4 through
259 here). The extra three ticks include the
transition to the pulse row. This puts the input
in a **command field**. Its bit budget depends
on the allowed range even when there is no TX
payload. A gate uses one credit and starts
looking at raw inputs at f+2.

[Signal.probe](../../Pinwheel/Collective/FlowDateProbe.lean)
reads a pulse on the last wire. Send one RX START
so f+2 is the last tick of the target date, at
origin + P(k+1) − 1. This returns zero for exactly
k and one otherwise. For width P+D and total
displacement u, including the last wire, require
u+D < P. The bit reaches the RX event two clocks
after sampling, is in the FIFO one clock later
and the engine is completed by the fifth clock.
This proves the receive action up to the FIFO.
Delivering the bit to the host is a separate check.
The source and probe results use the Ready execution
semantics, valid rows and acceptance of START.
Local `flow-proof-315..317`, standard axioms.

## Can a result be used twice at different times?

First use copies, one producer for each different
date origin. This will fail for a detector of
an earlier program when there is only one such
detector. Then try spending **instructions** in
place of copies. With P=12 and D=5, two pulses
with origins one stage apart have width 17 and
start ten ticks apart. Can we drive the first
pad for ten, both for seven and the second for
ten, after the same wait? Use the
[general pulse theorem](../../Pinwheel/Collective/Pulse.lean)
for the actual masks. Try more than one detector,
a gate and a source. Challenge the construction
with very short intervals, unequal input times,
spare-pad limits and instruction depth. Compare
word, service, wiring, latency and chip counts
to the separate-copy placement. Retain the
original timing tests. Same limits as above.

### Can the host go completely quiet?

Compare scheduled STARTs to simultaneous ones.
Try one or more silent pulse rows before the
stream, to pay the entire alignment cost before
waiting. Can every START frame end before the
first input pulse, with all host ports deselected
until the last possible output? Include adapters
and the RX arm time where possible. Use the same
timing checks, and charge idle alignment, joined
upload padding and maximum program length.
Distinguish from both preplanned service and
host interpretation of intermediate results.

## Comparison to finish the first-free tests

Use [the same small-test limits](collective-language.md#comparison-contract).
Check all 3^9 tables with two ternary arguments in
three parts. Check the pin-sharing interface on its
121 realizable profiles and the two-provider test
on every ordered pair of three-job graphs and masks,
one partition per first request mask. Retain failed
controls and previous receipts in place.

Price the cold [date cases](../../scripts/collective/flow_date_cases.py)
and run the five [network suites](../../scripts/collective/flow_date_demos.py)
on the simultaneous source bank. Use fresh
`language-dates*` tags. Limit this pilot to three
million edges and fifteen minutes per attempt. On
failure reproduce the smallest failing comparison,
record the cause and rerun the affected checks.
Compare every wire, release, packet outcome, stop
and RX bit to the raw model and separately to the
logical prediction. Require a real changed answer
in every designated timing failure. Use placement
and clock budgets to decide on RTL and gates.

Include the [six-job repair](collective-return.md).
Look for one local TX edit that changes a grant
cascade, an address, the next address and the
final RX bit. Hold the equipment, instructions,
clock assumptions and command times fixed. Compare
to preserving the original grant lists, direct host
calculation and scheduling the same responses on
one bus. Compare the 64-way permutation test and
48-vertex path to direct reporting and fixed slots.
Preload all START frames on those two, separately
from the experiment with continued fixed service.

After these checks close the current experiment.
Keep the research intact and take the smallest
useful examples to a [three-part demonstration](collective-showcase.md)
on the same digital chip. The calendar replay in
progress has its own [decision](collective-silence.md#connected-decision).
Let it finish before changing its runners.

## The compiler in use

```python
from collective.flow_dates import Date, first_free
from collective.flow_date_clock import Schedule, Timing
from collective.flow_date_install import install

a = Date("a", 2)
b = Date("b", 2)
k = first_free(a, b)
c = Timing()
s = Schedule(c.layout(first_free(a, k)), target=2, clock=c)
fixed = install(s.quiet(), {"a": 0, "b": 1})
print(fixed.budget())
```

Use `PYTHONPATH=scripts`. The [clock](../../scripts/collective/flow_date_clock.py)
computes each origin and a static release bound.
[Installation](../../scripts/collective/flow_date_install.py)
constructs images, connections and complete host
scripts. Use [the probe](../../scripts/collective/flow_date_pins.py)
to check the raw clocks even when the answer is
wrong. For a detector from an earlier program,
[attach it](../../scripts/collective/flow_date_attach.py)
at its own original level. The detector still
needs its first output for its original contact.

The [ternary table check](../../scripts/collective/flow_date_sweep.py)
passes for all 19,683 functions of two inputs.
**1,275** work at the original dates. **18,408**
need and admit one extra date. At every requested
delay compare to clustering by indistinguishable
prefixes. Verify actual evaluation after physical
placement. Across the three partitions there were
16,281,405 visits to producers in the expression
model. Componentwise maxima of 144 producers,
16 levels of gates, 84 nets and 4 inputs per gate.
This constructive bound says little about the best
implementation of a given table. No claim of
meeting a clock or fitting every such graph on
a board. Local `language-tables-01` and
`language-dates-01`, 15 focused tests.

```sh
for k in 0 1 2
do
  PYTHONPATH=scripts python3.12 -B -m collective.flow_date_sweep "$k"
done
python3.12 -B -m unittest test.test_collective_flow_dates test.test_collective_flow_date_clock
```

## Connected verification decision

`language-dates-source-02` at `5ddf3c4c` passed
in 156.167 seconds. 24 sessions, 2,676,693
chip edges, trace digest
`2875cefd79ca0b9eb6b59cdf9925b9ac00c6924bc35efa17d386341d32285fc5`.
All 16 cases from the three completed suites in
attempt 01 match after removing the [new reader
index](collective-return.md#a-reader-need-not-be-last).
Keep both attempts. In the 63-device comparison
the two matches shift from (537,824) to
(561,836). Final samples at 883 and 879 produce
1 and 0. The job change is one logical data bit
at port two. Frames and replies have their own
check bits.

```sh
python3.12 -B scripts/check-collective.py --tag FRESH --source-only \
  --suite date_sources --suite date_exits --suite date_controls \
  --suite return_jobs --suite return_controls
```

Run the same suites as `language-dates-01`
replacing `--source-only` with the verified
guard-03 inputs as [before](collective-protocols.md#simultaneous-pin-experiments).
Limit one attempt to 2.70 million edges in
each of regeneration, RTL and zero-delay gates,
at most four simulator processes. One concurrent
proof thread to finish the directory argument.
Preserve all receipts and failures locally.
Require exact equality of RTL and gates, and
equality to the pilot up to mode and partitions,
including five wrong answers. Stop on disagreement
or resource pressure. The independent raw traces
also check active contacts, transients and the
deadlines. A good packet by itself would miss
these timing errors.

## What it costs to go quiet

[Programs](../../scripts/collective/flow_date_cases.py)
and [checks](../../test/test_collective_flow_date_cases.py).
All prices include the equality receiver, cold
upload and release. One host port per device.
Service sums frame lengths over ports. Wall
takes the maximum duration on parallel ports.
All devices here use the same clock. Each case
has **zero payload TX**, one RX bit and a
private count in every named input's START.

| Problem, installation | Chips | Nets | Words | Commands | Service | Sample | Wall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 64 offers, timed START | 66 | 2 | 197 | 397 | 97,271 | 894 | 2,769 |
| 64 offers, quiet | 66 | 2 | 264 | 464 | 113,686 | 1,049 | 3,027 |
| 48 colors, timed START | 49 | 47 | 236 | 385 | 94,331 | 600 | 2,965 |
| 48 colors, quiet | 49 | 47 | 297 | 446 | 109,276 | 755 | 3,467 |
| 48 colors, separate copies | 600 | 553 | 1,799 | 3,601 | 882,251 | 600 | 2,475 |
| Copies, quiet | 600 | 553 | 2,466 | 4,268 | 1,045,666 | 755 | 2,977 |

Samples are after boot. In a quiet installation
every START frame ends at tick 245, before any
input date. All host ports are deselected until
the release schedule. Silent rows move waiting
time from the installer to the program. Both
copies and reuse pay that cost. Only the quiet
version with reuse is in the full replay for
these two examples. The rest are installation
prices, with raw checks in the clock tests.
Local `language-days-price-01`.

**Permutation.** Let each of 64 owners name a
slot in 0…63. Is every slot occupied exactly
once? Wire all 64 pulses together. Ask whether
the first gap is 64. No counts or multiplicities
are needed on the shared line. A duplicate must
leave a gap because there are exactly 64 offers.
Change owner 2 from 2 to 6. START count 3
becomes 7. The response pulse moves from 1,043
to 299 and the active-low RX bit from 0 to 1.
The gate allows five ticks per incoming wire,
one on the last. All are charged in this pair.

Directly reporting the offers takes just 384
raw bits. A host that knows them already should
mark 64 bits of scratch space and test for
coverage. Even a direct one-bit presence test
per date works in 64 shared binary slots if
the endpoints can synchronize and sample them.
The date gate replaces that receiver loop
with one wait. Its 12-tick date spacing and
high fan-in are real costs. A host choosing the
probe time based on a known answer could trivially
save work but would be doing the computation.

**Coloring.** For a path with edges to the two
preceding vertices, choose the first color
absent from their colors. Change the two initial
colors from (0,1) to (0,2). The final result
moves from 2 to 1. Since each result is at most
two, the 46 gate levels accumulate at most four
ticks of pulse displacement with two ticks per
edge. The nominal output origin is 720. A serial
three-date scan at each level alone would take
1,656 ticks. The quiet bank takes 460 ticks from
the first origin to the last. That comparison
is against barrier synchronization. A processor
with the two seeds can exploit the period of
three for distinct seeds, and needs none of
these wires. Use the path to **stress timing
and fanout**, not to claim a faster coloring
algorithm.

A local answer is sent again on a second pad
at 45 vertices. Each of these spends two more
rows on the 10, 7, 10 sequence. This saves 551
devices relative to the same scheduler restricted
to simultaneous reuse. Shorter images with
copies finish cold boot 490 ticks sooner here.
The two-layer equality example also exercises
this use of one detector at two different stages.
Replaying the date number in a model would miss
the physical two-pad constraint. No claim of a
minimum placement.

## First-free replay

At `547afe33`, `language-dates-pins-01` finished in
1,650.216 seconds. All five reports matched
byte for byte between RTL and the guard-03
zero-delay netlist. Digest
`357d0eb8f8e525109b71ead8daaed41976edd7cbc360d44f2ca67a414727d2ad`.
The regenerated traces match `language-dates-source-02`
above. 24 cases and 2,676,693 chip edges per model.
Apart from mode and simulator partitions, every
report field agrees with that pilot. The
initial tag `language-dates-01` was already used
for tests. The runner refused it before work
started. Keep both tags and earlier attempts.

| Control | First failure | Expected bit | Read |
| --- | --- | ---: | ---: |
| date-seam | Delay the second pulse six ticks. A hole at 1 interrupts coverage up to 2. | 0 | 1 |
| date-last | The preceding pulse, delayed seven ticks, covers the probe for 1. | 1 | 0 |
| date-climb | One tick per hop to successively higher dates breaks the climb to 6. | 0 | 1 |
| return-data | A delay of nine against eight picks job 0 at 433, before the sentinel at 445. | 1 | 0 |
| return-vote | Two late reply ticks keep 445 but lose the B vote. | 1 | 0 |

All five [controls](../../scripts/collective/flow_date_demos.py)
have valid transport and **no device fault**.
The wider window in `return-wide` succeeds.
For the proofs and the cost of using the date
again see [the six-job repair](collective-return.md).
Keep the receipts under `build/collective/`.
These digital checks close this experiment.
They give no measured pad or board margin.
