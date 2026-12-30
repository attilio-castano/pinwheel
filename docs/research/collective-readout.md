# The time between two stops

[Two feedback guards](collective-feedback.md) can run a program,
accumulate two integers and return all three results by stopping.
Even their last interaction can carry information. One example
makes the time between their stops a count of **adjacent free
slots on everyone's calendars**, independent of the start time.

This answers [the questions about the low tail](collective-weights.md#an-address-and-two-integers-from-just-two-edges).
The results below are for the existing digital engine. The two
guards and their counters are ordinary devices. The decoder measures
post-edge BUSY at each guard's host interface. It needs simultaneous
access or timestamps in the same units. Listen to either wire during
transmission and you can learn more. This is no secrecy guarantee.

## An example to run

```text
owner A       1110111
owner B       1111101
intersection  1110101      five slots, three runs, ends free
windows       ^^....        two possible two-slot starts
```

Each owner sends `11010` followed by one of two nine-bit words per
slot, `000001010` for occupied or `001101010` for free. AND on
the shared wire picks the second word exactly when **everyone**
offers that slot. Two guards C and E each see this wire on input
0. On input 1 C sees E's output and E sees C's. C wants both
inputs low. E wants 0 low and 1 high.

```text
 A ┐                ┌────── V ──────┐
 B ├─── X ──┬─────► C               E ◄──┐
 … ┘        │       └────── U ──────┘    │
            └────────────────────────────┘
```

The guard clock runs at half the sender rate, aligned to the odd
sender edges. X shows each bit for three guard clocks then zero for
one. Sinks and pull-ups are ideal. The first one starts the waits.
The next four symbols cost two matches on each guard. Senders need
one stream and halt, guards need one wait, one stream and halt.
There is no RX. All senders finish on a preset edge and leave X
low. Each host uses only the public length and its own bits. Both
guard hosts use only the public length. A reader can determine the
answer from the two guard stops and the end of the data.

| Example measurement | C | E |
| --- | ---: | ---: |
| Initial credits | 45 | 24 |
| Matches up to the end of the data | 37 | 20 |
| Credits left | 8 | 4 |
| BUSY fall on clock | 489 | 494 |
| Delay after clock 441 | 48 | 53 |

Clocks count from zero at the start of the active host schedules.
The deadline for release starts one guard tick after the latest
possible fall. With four simultaneous host interfaces, this example
takes 26 commands and **3,464 sender clocks from cold reset**. Each
owner supplies 68 bits, crossing the first refill boundary. Removing
one initial credit from C gives the plausible result (4,3,1).
Removing one from E gives (6,2,1). Both errors pass the transport.
Checking the interpretation of the loads matters.

For the shorter communication path, use the
[window chain](collective-runs.md). Two stages count all free slots
and overlapping two-slot windows. Their difference counts runs.
That design can stream one input bit per slot at four or five
sender clocks each, depending on timing assumptions. This feedback
example spends nine bits and 72 sender clocks per slot, plus the
tail. It also returns the last bit. The reason to study it is what
the same pair can be programmed to compute next.

## Deriving the measurements

Write N for the number of common slots, R for the number of maximal
nonempty runs, b for the last joint bit and A=N−R. A run of length
m contains m−1 adjacent pairs. Start in state 0 after the header.
Store a one in state 14. These states differ only in how soon E is
next eligible. The two words overwrite that memory differently.

| Previous and current joint bits | State after the word | C paid | E paid |
| --- | ---: | ---: | ---: |
| 00 | 0 | 6 | 3 |
| 01 | 14 | 5 | 2 |
| 10 | 0 | 5 | 3 |
| 11 | 14 | 5 | 3 |

Each new run saves one match in each counter. Each previous one
saves one more on C. With k slots the previous bits contain N−b
ones. Load `3+6k` and `3+3k`, including a spare credit on each.
The balances at the first raw sample after the data are

\[
 L=1+N+R-b,\qquad H=1+R.
\]

At most 7,281 slots fit in one 16-bit TX count, including the five
launch and header bits. The clocks above are relative to guard
clock `169+4(5+9k)`. The two state-specific formulas below reduce to

\[
 x=5+6(N+R)-5b,\qquad y=21+12R-5b+[A>0].
\]

Both stop by `6k+21+(k mod 2)` ticks. Alternating bits 1010… reach
the bound at every length. [CalendarCode](../../Pinwheel/Collective/CalendarCode.lean)
proves the joint input and balances. [CalendarClock](../../Pinwheel/Collective/CalendarClock.lean)
proves the time formulas, inverse and tight budget. The
[finite search](../../scripts/collective/bursts.py) found 75 ordered
word pairs with an invertible two-count map at length nine and none
shorter. This search assumes two of the 36 symbol states, a reset
to the selected state from either start and full rank in N and R.
It leaves different encodings and more memory open.

### An answer without a time origin

Subtract the two readings. Both occurrences of the final bit
cancel. Also N+R−2R=A, so

\[
 x-y+16=6A-[A>0].
\]

Use raw stop readings X and Y on the same clock. Then
`floor((X+19−Y)/6)` returns A **even if both timestamps have
independent errors of one whole tick**. This works without k,
the launch time or the data boundary. To get the other quantities
let O be the timestamp for the data boundary. Compute

\[
 u=Y-O-21-[A>0],\quad
 R=\lfloor (u+7)/12\rfloor,\quad b=[u<12R-2],\quad N=A+R.
\]

O too may be off by a tick. The first division tolerates a
difference error of two. The second sees `12R−5b` with at most
two ticks of error. The two intervals at any R are disjoint.
For the example, X−Y is −5, A is two, u is 31, R is three.

Test that k permits the inferred counts. Recompute the two ideal
delays. The span of `0, X−O−x, Y−O−y` must be at most two. These
tests are necessary and sufficient for **some** k-bit bitmap and
a common origin to explain the observations within one tick each.
[CalendarNoise](../../Pinwheel/Collective/CalendarNoise.lean) proves
the error bound. [CalendarRange](../../Pinwheel/Collective/CalendarRange.lean)
constructs a realizing bitmap and proves the converse. With errors
up to two, even with an exact origin, `10` and `11` produce ideal
delays (17,33) and (18,29) that can both look like (17,31).

These errors act on readings. Changing a clock edge or a wire
during a run can change the computation itself. The general
five-state programs lack even this reading margin. State 3 with
balances (2,1) gives (10,15) and state 4 with (1,1) gives (9,14).

## Two integers and a phase from two timestamps

Once X stays low the system becomes autonomous. This explains
why the right readout is a *pair* of times. In the long middle
part each turn consumes two credits on C and one on E in twelve
clocks. Once the other guard finishes, each C match costs six
clocks, or each E match eleven. Which regime starts first depends
on both balances. The short transient still knows the phase.

Count a match at its raw test, including a last match still in
flight. At that raw time the guard state describes the engine
two clocks later. After the last high, a guard releases on the
halt fetch. Only then does it adopt its idle level. C releases
permanently and E pulls low. Omitting the extra release of E can
change the amount of work left on C.

For state 0 and **arbitrary positive** remaining credits L,H
the post-edge stops are

\[
 x=6L-1,\qquad y=11H+10+\min(H,\lfloor L/2\rfloor).
\]

[DrainBase](../../Pinwheel/Collective/DrainBase.lean) proves the
initial cases and induction by the twelve-clock turn. Each of the
36 symbol states reaches this phase after a fixed number of low
ticks j with adequate credits. Small reserves may end the run
before this happens. The complete formulas use ten row constants,
[listed here](../../Pinwheel/Collective/DrainRows.lean). In each
row there is a short piecewise offset f with range of width at
most two and three constants g,h,d. With saturating subtraction
inside the minimum the formulas have the form

\[
 x=6L+f(L,H)-2,\qquad
 y=11H+g+\min(H-h,\lfloor (L-d)/2\rfloor).
\]

[DrainCurve](../../Pinwheel/Collective/DrainCurve.lean) reduces
the remaining proof to entering the turn with L=5,H=4, a finite
8 by 5 rectangle and the two edges of the rectangle from which
one survivor continues. [The finite check](../../PinwheelWitness/Drain.lean)
runs in the Lean kernel. This proves the formulas for all positive
natural reserves. A Ready history also has the hardware's finite
credit constraint.

### Which states can be read together?

Assign each row its key j modulo 12. **A set of states is readable
for all positive credit pairs exactly when its keys are distinct.**
Here readable means identifying the state and both remaining credit
values from the two terminal delays. The system has twelve classes
of sizes 1, 2, 4, 3, 5, 2, 5, 3, 1, 1, 3 and 6. Choose any one
from each for a largest set. The 64,800 possible sets include
`0 1 2 3 4 5 6 7 10 11 14 18`, covering the five programmable states.

1. To see the obstruction, write j=12a+q with 0≤q<12. Suppose the
   visit to phase zero at j consumes C₀ and E₀. Choose balances
   `10+C₀−2a` and `5+E₀−a`. All rows in this class stop at
   **(59+q,70+q)**. In fact the same two credit loads 29 and 16 and
   the same 34-bit TX length reach every one of these examples.
   [DrainAlias](../../Pinwheel/Collective/DrainAlias.lean) supplies one
   input per row. [DrainChecks](../../PinwheelWitness/DrainChecks.lean)
   checks the inputs and shows the limit holds even knowing the setup.
2. To see sufficiency, remove whole twelve-clock turns from both
   measurements while x≥30 and y≥35. Next subtract six from x
   while x≥54 or eleven from y while y≥59. [These steps](../../Pinwheel/Collective/DrainReduce.lean)
   preserve the key on true observations. At the reduced point a
   [lookup](../../PinwheelWitness/DrainBox.lean) on 604 occupied pairs
   suffices. The kernel checks every reserve pair 1…9 by 1…5 on every
   row, including any overwritten cells. The executable
   [decoder](../../scripts/collective/drain.py) batches the reductions
   by division. From the chosen row and the original readings it
   recovers L by division by six and H by inverting the minimum.
   Recompute both delays before accepting.

The general classification and recheck are in
[DrainKey](../../Pinwheel/Collective/DrainKey.lean). The bound is
on a terminal observation with this low tail. It does not bound
the number of internal states a program can use, or the information
available by tapping additional wires or restricting the balances.

### Connecting the program to the pins

[DrainProfile](../../Pinwheel/Collective/DrainProfile.lean) follows
the stream PC through the last high, fetch and halt. [DrainClock](../../Pinwheel/Collective/DrainClock.lean)
tracks the two samples in flight on each feedback wire, proves BUSY
up to the predicted fall and proves uniqueness. The theorem starts
with two guards armed for the launch and takes the resolved data
waveform as a premise. It requires an exact low interval and no
restart through the deadline. The [bank driver](../../scripts/collective/weighted_pins.py)
tests the other side of that assumption with real TX programs in
the digital model, reconstructing every input from pre-edge drives.
The theorem alone does not prove host scheduling or source upload.

Use this as a terminal operation for any sequence of
[conditional commands](collective-choice.md). For each input
digit and each guard, compute the least and greatest cost of the
remaining list. Add the charge on each branch to its successor's
cost, then take the min or max. At the end of the list both costs
are zero. Five digits suffice at each step. Use a table per step
for linear time. The mathematical recursion in
[ChoiceRead](../../Pinwheel/Collective/ChoiceRead.lean) describes
the recurrence without implementing a cache.

Let m,M be the extrema at digit zero for one guard. Load `3+M`
to include the header and one spare. The maximum reserve is
`1+M−m`. Both bounds are optimal for independent choices at every
occurrence. Knowledge of correlated answers could lower them.
Any program fitting the TX count fits both credit loads. For
maximum reserves L,H, a conservative deadline after the data
is `max(6L+5,12H+10)`. It need not be tight.

The five-symbol final probe is gone. With a command width n and
s commands, each sender spends `5+ns` symbols. From the two
timestamps the reader gets the digit and the two reserves. For
each guard subtract the reserve, header cost two and s times the
common instruction price from the initial load. This returns
the **signed** contributions along the actual path. Neither the
private answers nor intermediate states enter this computation.
The [checked theorem](../../PinwheelWitness/DrainChecks.lean)
`Choice.Command.timestamps` discharges the table hypotheses.
A full read ends the computation. To continue the current state
use the U probe instead.

## How to check

```sh
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.CalendarRange PinwheelWitness.DrainChecks
python3.12 -B -m unittest test.test_collective_bursts test.test_collective_drain
```

The [journal](journal.md#2026-12-30--the-two-stop-times) tracks
the public-pin replays, clock controls, earlier failed predictions
and their local evidence. No new routing, pad timing or physical
test was performed.
