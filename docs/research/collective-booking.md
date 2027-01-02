# Can the bus solve a scheduling problem?

## Discovery and test

In [the density search](collective-union.md#costs-of-exporting-a-result),
one of the fastest ways to test membership was rejected for a
data-dependent price. Look at the actual transitions instead.
At `624fd9e9`, try three-symbol blocks A B 0, starting at
index 0 in the existing [pair of feedback guards](collective-feedback.md).
A and B are distinct questions. Each participant supplies two
bits for each date. A is high when **everyone** allows a booking
to start on that date. B is high when everyone allows one to finish.
A start cannot be revoked and an early finish is ignored. Treat
the interior as a required duration, with no other permission
needed in the interior. Resource conflicts are modeled by
disjoint closed intervals, at most one reservation at a time.
Ignore an unfinished interval when stating the objective.

| Start | Condition | Next | C,E used |
| --- | --- | --- | --- |
| 0 | A false | 0 | 2,1 |
| 0 | A true | 6 | 2,1 |
| 6 | any | 15 | 2,1 |
| 15 or 26 | B false | 26 | 2,1 |
| 15 or 26 | B true | 0 | 1,1 |

Conjecture that the lost matches equal **the largest possible
number of bookings** among all lists of disjoint intervals
with approved endpoints and at least three dates each. The chip
takes one path. Show why that path attains the optimum and give
counterexamples to nearby rules. Compare with enumerating all
possible intervals and with the best obvious linear algorithm on
the already combined data. Ask what each participant, or the
reader, must actually know. The two compressed answers may not
suffice to recover the schedule itself.

## First protocol

Send `11010` including launch, one A B 0 per date and no end
command. After launch the four remaining bits of the header
should cost 2,2 and reach 0. If there are k dates, try C and
E budgets 3+2k and 3+k. At data end the reserves should be
1+count and 1. Predict the C delay to be 5, 7 or 9 plus
six times the optimum. E should take 20 ticks with an open
booking, 21 for no bookings and no open one, 22 after at least
one completed booking and no open one. This would permit a
single C timestamp relative to the end of data to give both
the count and whether the lane is empty. Check the distinction
between dates completing an interval and dates available to
start one. A simultaneous finish and restart at the same date
is excluded.

## Questions

1. Can we emit the actual decisions as well as the optimum
   without extra data symbols or an active host? Check the
   sampled signals before, during and after each phase. Does the
   faster clock help? Distinguish a pin event from one captured
   by a legal receive program.
2. Seek a fixed ending that reports optimum, one of three live
   states and perhaps other statistics robustly. Charge the extra
   symbols, matches, load limits and time. Check all three reading
   errors including the reference. Try an instantaneous state
   measurement that lets computation continue.
3. Derive a compositional rule for scheduling. What small
   boundary object summarizes a whole time interval? Can another
   scheduling policy run on the same fixed pins? Vary the policy,
   minimum length, reset and closing conditions, and the
   accounting. Does any variation defeat the greedy optimum?
4. With the same pulse model search for shorter programs than
   three symbols per date, with two independent local answers
   per date. Compare to an ordinary dedicated controller with
   wired consensus. For deterministic serial publication count
   a worst case using [Blackboard](../../Pinwheel/Collective/Blackboard.lean).
   A centralized scan already gets one bit of agreement per wire
   round. Price that alternative too.

## Limits

Start with raw transitions, Lean and independent enumeration.
Use the [initial allocation](collective-protocols.md#initial-allocation).
Allow up to two million live search states per partition,
one main search and bounded proof builds. First compare a
handful of short cases to all legal schedules and exhaustive
small bit strings. Test large examples against an independent
dynamic program. Record proposed pin tests and their expected
answers, size and controls before using the existing pin runner.
Wait for the full gate tour before running any new simulation.
Use fresh tags under `build/collective/`. Keep the RTL, entry,
pad assumptions and public interface fixed.

## One guard and a possible algebra

An index q = k·count + stage, with stage 0 free, 1 newly
started, k−1 ready, seems to advance by one exactly when
enabled to make progress. At the first position in a turn
test A, at the last test B, advance automatically everywhere
else. One day then gives a nondecreasing map of integers,
commuting with addition of k. This is exactly the type of
lift found in the [single-guard study](collective-cycle.md).
Investigate whether the **unreduced** lift explains the
optimization property. Compare it to the high-water mark of
all legal schedules. Ask which lifts days can generate, whether
all appear up to a common number of turns, and whether lifts
can summarize a block in constant space for a fixed k.

Try to move the scheduling calculation onto one guard, charging
the endpoint approvals and all bindings under AND. Keep the frame
independent of the choices. Compare constant, A, B and A AND B
symbols. Allow either polarity and a fixed boundary. If a full
approval always advances the progress by one, follow its orbit
to obtain candidate phases. Test all other inputs against the
required update. Look for a telescoping charge identity across
the cycle as well as a phase identity. Compare to sensing every
boundary and counting locally. Use the same bounded raw search.

In the original two-guard version, the first raw checks give
a stronger target. At guard tick 9 of a date (0 through 11),
U seems to give occupancy **after** and V occupancy **before**
the date, even in the last date with minimal reserves.
At tick 4, U gives the earlier occupancy. Can all participants
read out the actual decisions by receiving their own U signal
at ordinary TX sampling times, and sending two fixed low bits
into the drain? Test an independent listener delayed to tick 9
as well. Include pending last bookings in the check.

## A general protocol to test at `468e8bec`

The two-bit, one-guard search found a stride-six solution.
It reverses the columns. The first bit is finish and the second
is start. Each appears three times followed by one high boundary.
The phases 5,3,1 advance on start, an automatic day of waiting
and finish respectively. Every date should spend one match
and every completed booking **adds** a match. This suggests a
family at all odd numbers of phases.

Take m ≥ 2 ordered checkpoints. Every checkpoint on every date
has its own independent approval bit at every participant. An
action is allowed only by unanimous approval. Count complete
series of checkpoints, separated by at least one intervening
date after every checkpoint except the final one. A new series
may start immediately on the date after a final one. Maximize
the number of completed series and, secondarily, progress in
the next series. Allow stopping part way through. Also report
the selected checkpoints, including any partial series, and
distinguish those that made up completed series.

Let k = 2m−1, let s ≥ 2 set the time scale, p = sk and
T = 2sm. Each participant sends every date in **reverse**
checkpoint order. Each bit has 2s−1 data ticks and a released
boundary. A guard tests for a high line with stride p. At the
start of the day represent stage j by q = p−1−sj. Even stages
j = 2i require approval i and odd stages advance automatically.
An approved checkpoint i should match 2s(m−1−i)+s−1 ticks
into the date. Otherwise the next boundary should absorb the
match. A successful last checkpoint should give an extra match
at the last tick of the date. Seek a proof by composition,
including both the time and charge.

For n dates choose 2+n+floor(n/k) matches, including one to
launch and at least one left to drain. Try guard low s−1 and
high p−s−1, one high-matching guarded stream followed by halt.
On a final all-high tail, expect the BUSY fall, measured from
the first tick after the n dates, to be

```text
p (2 + floor(n/k)) − s + 1 − s P
```

where P = k times the maximum number of completions plus the
stage reached. Check every off-by-one, including the last
transition into idle. The guard output is driven low in high
phase. Sample it at the beginning of each symbol of the following
date. This seems to yield precisely the chosen actions in their
own positions with a one-date delay. Include m extra ones to
read the last such date. Try a displaced return wire by up to
s−1 ticks, then s, without changing X. Vary timestamp errors
separately. The timing guarantee for the data wire itself is
exact alignment in the first experiment.

Compare a known-stage adaptive protocol, a controller that
needs to handle all incoming stages from the same message,
simultaneous senders with no feedback even over the entire
calendar, and arbitrary interactive serial protocols.
For one booking try reindexing the cells by date minus twice
the checkpoint number. Study the set of nondecreasing paths
on the remaining rectangle. Does its union characterize the
least information a local sender could possibly supply? Count
usable cells, framing, slots and active clocks separately.
Look for a sharp statement about the cost of exposing all
the decisions. Test empty availability and complete approvals
as well as cases with no feasible booking at all.

## Pin test design

Use the existing Bank bridge. First evaluate the Lean executable
on fixed external stimuli, with one to four providers. Use cold
connected upload if every idle pin releases. Use separate schedules
for each host. Offset guard START to put its first test within
the single zero prefix bit. Measure this alignment explicitly.
Check the exact raw inputs, commands, offers, exports, ACK, release,
every BUSY fall, decoded actions and optimum. Price the cold boot,
including all the independent host ports.

The 22 dates in the example below require a 70-bit duplex transfer
per provider at m=3, s=4. Expect complete jobs (1,4,6), (7,9,12)
and (13,15,19), then a provisional action at 20. Expect progress
17 and BUSY delay 49. Withhold approval for checkpoint zero on
date 1 and expect progress 14 and delay 61. Keep the other columns
unchanged. Check a return delay of four and load errors of one
match in each direction. These could leave the commands accepted
but give incorrect answers. Include an empty schedule, all dates
available, further than one host refill, a faster TX-only version
and a larger clock spacing. After the gate tour, allow up to two
million observed chip edges per model for these checks at RTL and
on the same frozen zero-delay gates. Any larger scale trial needs
its own estimate.

```text
001 101 010 000 111 001 101 111 011 110 001
000 111 110 011 010 111 000 110 001 111 010
```

### Vary the clocks

The exact-alignment script above uses one released tick per
symbol. Even a single tick of skew between transmitters could
destroy that boundary. With a guard clock twice as fast as
the senders, there are two opportunities to see the release.
Spend this margin on a forward skew of one fast clock and
try sampling the reply one sender tick earlier by moving
its low duration from three to two. Count in guard ticks.
Scale s=8 should then permit six ticks back as well as one
outward. Keep both data and receive clocks at one bit every
eight sender ticks. Check all-zero and all-one inputs, varied
delay per provider, the same example, a longer transfer and
a return path just outside the proposed tolerance. Try time
variation within the bounds in the mathematical model. With a
16-clock symbol and a common release window this may still
give a useful result at the usual four-clock guard phase
resolution. Charge the extra clock rate explicitly. Use
the same suites and aggregate digital test budget as above.

### A window for every match

Measure from the **start** of a released boundary, shifting
the previous origin by 1−r when the sender period is r guard
clocks. Let D < r be the largest forward delay, let B bound
the return delay, and let s ≥ 2r. Candidate match times have
the form ws+ε with 0 ≤ ε ≤ D, for an integer w. Even w are
released boundaries. Inside each symbol all the tests at odd
w read the correct bit, for any ε. On a zero, the wait should
last until the next boundary window. On a one, the match should
keep the old ε. The same for the mandatory wait at an even w
if X is already high at the instant of eligibility. The ε
can change even with fixed wires and should remain bounded
even with varying delays. Test the last cycle separately.

The match that selects a checkpoint should release G from
1−s+ε through ε relative to its next sampling time. The other
matches should be outside that window. Aim for D+B < s. For a
timestamp reader, allow a lateness between 0 and D in the
result plus independent errors bounded by ρ in **both**
timestamps. Try D+4ρ < s and seek witnesses at equality. Test
against variable disturbances at every tick. Compare to removing
the release entirely by moving one sender out of phase.

### Information and composition

Measure information for existence and count even if no selected
actions are returned. Investigate exact equivalence classes of
private inputs by probing with another participant. For a shared
AND packet, try a lower bound from considering a private row
which denies just one cell. Construct a family of legal paths,
one through each cell, such that two different chosen cells
never both belong to both assigned paths. Test when enough
contributors can enforce a different output coordinate for
each cell. Compare ordinary deterministic serial communication
with feedback, and look for a way of attaining the same scale
on an interactive wired network. Also study composition of days
as nondecreasing maps of unbounded progress, recording full
turns. Classify what these maps can express and seek exact
synthesis times. Use the same search and proof limits.

## Interpretation

This objective has a second use as a pattern detector. Let
one checkpoint describe a kind of event, such as a sensor
reading, a request or a machine being ready. An ordered complete
job is then an occurrence of a serial episode. The calculation
counts the maximum number of disjoint occurrences, with a lower
bound on each internal spacing. Counting nonoverlapping occurrences,
using state machines and imposing inter-event constraints have
precedents in [Patnaik et al., *Accelerator-Oriented Algorithm
Transformation for Temporal Data Mining*](https://people.cs.vt.edu/naren/papers/AlgoTransformMining.pdf).
We use discrete dates with simultaneous flags, no upper gap
constraints and unanimous inputs supplied separately. The
experiment here puts the reduction, optimum, and return of the
selected events in the timing of a stream. No priority claim
is intended.

The lower-only constraint matters. Suppose a finish must be
exactly two dates after a start, there are starts at 0 and 1
and the only finish is at 3. A device committing to 0 loses
the job available to a device waiting for 1. The proof below
lets any later checkpoint be taken after any sufficient delay.
It also prices every job equally. An early low-value booking
can preclude an overlapping valuable one.

In [Booking](../../Pinwheel/Collective/Booking.lean), a progress
value x counts stages. Every day either sends x to x+1 or leaves
it fixed. Such a map preserves order. In particular, if x < y,
even moving x and holding y cannot reverse their order. Thus
advancing whenever possible is achievable and dominates every
schedule at **every prefix**. Taking the quotient by k gives the
optimum number of complete jobs. There is also a stability law.
After changing arbitrarily many permissions on just one date,
the optimum can differ by at most one job. This follows because
the suffix map is nondecreasing and commutes with adding k.
The intermediate actions can change on many dates.

## Clock theorem

[GuardFlight](../../Pinwheel/Collective/GuardFlight.lean) derives the
guarded stream from an accepted START at f in the runtime Ready
execution. The first eligible raw sample is f+s. If t is the first
matching sample, the next eligibility is t+p. Pin 0 is driven low
except for a release from t+p−s+2 through t+p+1. On the final
match it goes to fetch instead, and BUSY falls at t+p−s+2.
The statement uses a stream at address zero and halt at one.

[BookingDay](../../Pinwheel/Collective/BookingDay.lean) uses anchor a,
the start of the released boundary **preceding** the data. Work
in guard ticks. Within a date at stage j, the first eligible raw
sample is in the window starting at

```text
w = a + (k−j)s
```

and ending at w+D. The input need only satisfy `Line`. On
approval, or an automatic wait, the signal must match at w+D.
On rejection it must fail throughout [w,w+s) and match at w+s+D.
It must also match at a+T+D. All stages of the date share the
same waveform. Thus the first match lands in the intended window,
or one window later on rejection. Its next eligibility is in
the corresponding window of the next date. The exception is a
successful final checkpoint. Then another match lands at a+T
through a+T+D before the guard continues at stage zero.

For checkpoint i, sample G at a+(k−2i)s+p+1. The sample can
come from l ticks earlier, with D+l < s. The proof `day` says
the pin is released there **iff** j = 2i and approval i is
true. The earliest possible second release misses even the last
sample. The bound permits l to vary on every sample. This is
a pin statement at the Ready guard. Recovery from a quad host's
actual RX queue is tested separately.

[BookingClock](../../Pinwheel/Collective/BookingClock.lean) proves
`schedule`, `first` and `Answer.optimum`. Start in any stage x < k
and choose any cap ≥ x+n. Use count 2+n+floor(cap/k) and a launch
match between a−xs and a−xs+D. For an empty schedule use x=0,
cap=n. For arbitrary inputs supply the specified date signals
and release X for the finite drain. All decisions then appear
on G as above. Relative to a+nT+1, BUSY falls after

```text
(2+floor(cap/k))p + 1 − s − s P + ε       with 0 ≤ ε ≤ D.
```

Here P is the greatest progress attainable from x and includes
x itself. `conservation` is the key accounting identity. The number
of consumed credits through n dates including launch is
1+n+floor(P/k). The remaining distance to phase zero and the
remaining credits together measure the **whole** progress.
One START and no further START through the deadline suffice to
identify this edge as the first fall. For independent timestamp
errors bounded by ρ the decoder recovers P if D+4ρ < s. At
equality `alias` shows that even progress 0 and 1 admit a common
observation in this interval model. That statement concerns
timestamps alone. A cross-check from RX recomputes progress
from the actions and flags all four specified controls. It
cannot detect arbitrary changes that preserve progress.

## Testing a complete block summary

At `545de790` plus the clock theorem, try a panel of k guards
and two or three sources. One schedule supplies a block to all
the guards. Start guard j at a−(j+1)s so that its first match
is at a−js, using a prefix of ones where needed. Choose
cap=n+k−1 throughout. Can the same pins produce the entire
unbounded optimum map? Test composition under both block orders,
noncommuting alternatives, direct execution and a missing
stage. Receivers may record the selected actions for one
designated initial stage. Count all the extra guards, setup,
tail duration, timestamps and combinations. Give no scaling
credit for an untimed host operation. Begin with the same source,
RTL and gate budget including the 207,415 edges above.

## From TX acceptance to RX capture

[Network.solve](../../Pinwheel/Collective/BookingNet.lean) now
connects the participants as well. For a duplex sender let r be
one or two guard clocks per local tick. Set the TX and RX period
to 2s/r local ticks, choose low duration 4−r and use enable mode
on bit 0. The [generic duplex theorem](../../Pinwheel/Collective/Span.lean)
relates TX acceptance, each reserved bit, the entire pre-edge
output and each added RX sample. [BookingPorts](../../Pinwheel/Collective/BookingPorts.lean)
locates those symbols in the calendar and maps the local sample
back to the guard's clock. Sender and guard clocks have the
integer phase relation of the Bank simulator.

Every participant drives its own answer for 2s−r ticks,
then releases for r ticks. Each tap may have a different
delay **at each clock** between zero and D. With D < r and
r+D ≤ s, all the contributors supply their actual bits
throughout the required data window and all release by the
last permissible boundary test. This proves the guard input
contract for the unanimous calendar, in [BookingWire](../../Pinwheel/Collective/BookingWire.lean).
The return delay may vary independently up to s−1−D.
For r=2 and s=8 this permits one forward and six return ticks.

The proof starts at aligned sender reservations, with the
prescribed bits actually accepted by their deadlines, empty
prior TX consumption and space for RX at each reservation.
It assumes the launch prefix, guard START and high drain
conditions of `Setup` and a final date of symbols for capture.
The conclusion identifies what was captured in the engine's
bit trace on each participant as well as the guard's timing
answer. It imposes no precomputed aggregate on the data dates.
The finite Bank replays additionally exercise particular cold
uploads, queue servicing, receipts and releases. Neither layer
establishes electrical timing, changing clock frequencies,
long-wire behavior or an analog fan-in limit.

## Inverse problem

Given the desired map F on progress, what is the shortest calendar
which implements it? Work on k=2m−1 phases, retain the full turns,
and allow arbitrary daily approvals. Compare to exhaustive search
on small m. The following construction at `c107ee41` needs testing
and proof. Write F and the starting positions as infinite increasing
lists with a shift of k every k entries. Use unbounded progress from
each input. Nondecreasing allows ties. Assume F(j) ≥ j.

Keep particles with different destinations apart. For e(j) equal
to one when F(j) < F(j+1), zero otherwise, compute the least positions
B(j,t) at every date compatible with these distinctions. Start at j.
Every odd slot must move. Push the resulting lower bounds to the
right with gaps e. Check the wrap. For length n the necessary
conditions are B(j,n) ≤ F(j) ≤ j+n. Try to attain **every** such
map by taking positions max(B(j,t), F(j)−n+t). If two particles
meet, can these histories be realized by the same signal? If so,
any feasible map can already be attained at its largest displacement.

Also vary the allowed total turn count. Does every nondecreasing
lift appear after adding sufficiently many turns? Look for exact
length and waiting bounds in terms of the number of distinct
outputs per turn. Record both the shortest possible calendar and
the price of choosing one common length for a whole library.
Check small powers directly, retain counterexamples and use the
existing two-million-state search and proof budgets.

### A possible closed form

In the unfolded order write C(h,j) for the number of strict
target increases from h to j and Z(h,j) for the ties, including
the seam. Think of the recurrence as spending one unit to
traverse a strict increase. In a walk starting at h, every odd
position can be crossed using a date instead. Is the least
position B(j,n) the maximum over h ≤ j of the smaller of

* h + C(h,j) + n and
* the (C(h,j)+1)st even slot at or after h, counting parity
  modulo k?

If true, a feasible target must satisfy a family of interval
inequalities. Whenever the number of even slots in [h,F(j)]
is at most C(h,j), length n should be bounded above by
F(j)−j+Z(h,j). Test exactness. At shortest length the range
of displacements is at most the number of ties per period.
Perhaps one extra turn always suffices for normalized targets.
Vary rank R. Moving the left endpoint back by k adds R strict
increases and m waiting positions. This suggests a sharp
change at R=m and an exact translation law for the longest
possible implementation above that rank. Compare to direct
simulation, and test the special case with no ties.

### A compiler

[Summary](../../scripts/collective/booking_maps.py) composes
blocks, tests lengths, chooses a representative with the fewest
dates and emits an entire calendar. The [synthesis study](collective-synthesis.md)
gives the argument, bounds and a transient counterexample.

### Panel predictions at `1828d79f`

Use the 22 dates above and the split after 11 dates. Here every
source idles high before the first bit. The only launch bit needed
is the last idle boundary just before the first data drive. With
r=1 and s=4 put the first guard test at that boundary for stage
zero. Move it earlier by four ticks for each higher stage. Check
the pre-edge, including any interaction with TX reservation, before
accepting a header-free panel.

| Block | Expected progress for all starts |
| --- | --- |
| A, first eleven | 9 10 10 10 14 |
| B, next eleven | 9 10 10 12 12 |
| A′, remove the first checkpoint at date 1 | 5 10 10 10 10 |
| B′, permit the last checkpoint on B's date 0 | 9 10 10 12 14 |
| AB | 17 19 19 19 22 |
| A′B | 14 19 19 19 19 |
| BA′ | 15 15 15 20 20 |

Require composition of the measured summaries to match direct
transmission. B and B′ should differ only at the last start,
showing why omitting it spoils AB. Also send an 18-date exact
implementation and a three-date implementation with three turns
removed. Include the two-date, nine-stage exception, then the
same function plus one turn at lengths 11 and 23. Price all the
clocks. The data supplied to the inverse compiler is public,
including the whole desired function. These shorter programs
preserve a progress transformation. They are unsuitable as an
encoding of private approvals or as a way of replacing dated
decisions. Include them only in the synthesis comparison.

### Service-time test

The panel source pilot shows an inversion. Every guard in the
18-date exact program stops 116 clocks earlier than in the
22-date program. Yet the cold run through every RELEASE takes
2,519 clocks versus 2,506. The shorter run fits the first TX
offer. The initial script then defers all RX reads to the end.
The longer one overlaps the reads. Hold bits, programs, model,
counter, timing and approvals fixed and try taking the reads
as soon as a full chunk or the final tail can be promised,
including in the short cases. Start from the established
32-bit overlap cadence. Reuse the same panel budget. Preserve
the comparison at source level, require identical schedules
and every stop, and take the better script to replay.

### Source results

All twelve panel results matched the predicted transformations
in the connected Lean model. Each provider uses one TX and one
RX. Each guard sees the identical TX bus. Every provider
listens to guard 0. The other summaries need the individual
BUSY timestamps. For these programs the last idle boundary
suffices for launch. The CPU combines summaries by divmod, a
lookup, and adding back turns for each stage. No timed host
implementation of this combination is assumed.

| Program | Bits per provider | Guard stops from start of scripts | Commands | Cold before | Cold after |
| --- | ---: | --- | ---: | ---: | ---: |
| A | 36 | 663 659 659 659 643 | 43 | 2,351 | 2,242 |
| B | 36 | 663 659 659 651 651 | 43 | 2,351 | 2,242 |
| A′ | 36 | 679 659 659 659 659 | 43 | 2,351 | 2,242 |
| B′ | 36 | 663 659 659 651 643 | 43 | 2,351 | 2,242 |
| AB | 69 | 935 927 927 927 915 | 45 | 2,506 | 2,498 |
| A′B | 69 | 947 927 927 927 927 | 45 | 2,506 | 2,498 |
| BA′ | 69 | 943 943 943 923 923 | 45 | 2,506 | 2,498 |
| Exact resynthesis | 57 | 819 811 811 811 799 | 43 | 2,519 | 2,242 |
| Up to three turns | 12 | 459 451 451 451 439 | 41 | 1,970 | 1,970 |

Cold time is measured in common clocks through the last RELEASE,
with 736 clocks of installation in parallel on all seven chips.
The revised script preserves every program, input, output, stop
and command count. It moves reads earlier. The two 11-date panels
can also run concurrently with fourteen chips, each group with
its own X and G. Each uses 36 bits on X versus 69 for AB,
so the parallel version incurs an additional return date across
the two segments. The cost of composing and reporting results
is additional. The second segment's captured decisions are only
the stage-zero version. To recover actions at another start, tap
the corresponding guard or run again. A panel reports **all**
final progress values but a single captured action path.

Changing just the very first finish permission of B makes B′.
They agree on the first four inputs. AB starting at zero needs
the fifth because A reaches 9. Using B gives 17 and B′ gives 19.
A′B versus BA′ gives 14 versus 15, changing the number of
completed jobs from two to three.

### Repeating the pin comparisons

Include the nine [timed hold panels](collective-holds.md#connected-source-comparison)
with the 15 single-stage and control cases and the 12 panels.
Expect 562,577 chip edges per model. Use the
[common tool setup](collective-protocols.md#simultaneous-pin-experiments)
and fresh tag. Stop on a disagreement or resource pressure.
Keep the same one-job and aggregate limits.

```sh
python3.12 -B scripts/check-collective.py --tag "$NEW_TAG" \
    --suite bookings --suite booking_controls \
    --suite booking_panel --suite timed_holds \
    --netlist "$GUARD_NETLIST" --models "$IHP_MODELS"
```

Replace the last line with `--source-only` for just the simultaneous
Lean model. Omit the last line and final backslash for RTL only.

### Integrated result

All 36 cases passed at `074ebae4`, including the four designated
failure controls. The complete JSON for each suite was identical
across RTL and frozen functional gates. Every source trace digest
matched the earlier pilots. The [receipt](journal.md#booking-on-the-frozen-gates-december-30)
includes 562,577 chip edges per model. Neither simulation has wire
or cell delay. Replay delays are discrete input stimuli. The next
application is [private functions on a shared wire](collective-catalan.md).
