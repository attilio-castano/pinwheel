# Order statistics on a live offer stream

Question opened at `6b9d1ea9`. The [first plan](collective-skew.md)
uses returning pulses to stop later tests. What if we keep
testing and use **one guard as a counter**? Can several
listeners choose their own question on one execution? Try
the [hardest passive question](collective-queries.md), first
plan and exact count.

## Comparison and risks

Keep the two private tables, our choice rule, the digital
one-tick uncertainty model and periodic streams. Remove the
echo feedback. A listener on the returning veto net and A
strobe starts with q credits. Try 1 ≤ q ≤ N+1 with **no
change** to the programs or data traffic. Charge any change
in initialization, wiring or time. A pulse at B should veto
exactly the next A opportunity. Start B hot to veto the first,
and keep the blank to observe the very last row. Test whether
a guard can count all openings, even consecutive ones, and
finish without interfering with the computation.

Use T = 352 and E = T+12N as in the previous study. If at least
q good windows exist, predict a BUSY fall at T+12(j+1)+4 or
one later, for j the zero-based q-th good index. Otherwise
try E+17+10(q−h−1) or one later with h the exact number of good
rows. These times are relative to the run before adding boot.
In particular q = N+1 should always yield a count. Verify the
offsets from the terminal transition, including the release
of all other chips. Try changing one private approval to flip
the answer with identical runtime packets. Use zero, mixed
and one tick delays and an out-of-budget control. Check
whether a lost event can change which later assignment is
returned. Seek a contract for **any** event stream and prove
its connection to offers.

Compare with the original feedback version and the
[serial](collective-formulas.md) and [passive](collective-queries.md)
bounds under their assumptions. Include both total clearance
and time until the answer and data are available. Charge every
host, packet, wire, program, credit and chip. One search or
simulation at a time, up to four vvp workers, single-thread
proof development. Try up to five million source chip edges,
including failures, then decide which cases merit RTL and
functional gate replay. Fresh attempts under `build/collective/`.
No change to guard-03, wiring rules or competition entry.

## Panel and proof target

For k = 8, N = 512 use q = 1, 28, 57 and 513 **at the same
time**. Use 55 fixed feasible rows, fixed row 347 and the
two optional rows 19 and 511. Each is toggled by granting
option zero at one private cell. Check the steps from 56 to
57 to 58 good rows. Every owner's table admits every row in
isolation. At k = 12 run just one listener at either 40 or
513 and compare the entire installation and host schedules.
Check that only one START changes. These two panels plus
four two-row timing controls and four one-row corner cases
fit the planned five million source edges.

For proof, first take any stream of N digital guarded tests
spaced 12 apart. Let u = T+12 be the opportunity for the
first actual row. Require a guaranteed contact on the
second tick of each positive event, no contacts in a negative
test and the prescribed gaps. Require clear contacts at
u+12N+1+10j or one later, with the second tick guaranteed,
and no restart. Derive the ordinal or exact shortfall directly
from the Ready guard. Separately discharge these hypotheses
for collective offers. A listener output is disconnected,
so a terminal short pulse cannot change the data.

A possible extension is to reuse the second listener input
for an individual filter. The returning net already contains
a mask. Test this separately after the unfiltered case,
charging all additional data and guards.

## Generic listener

[Count](../../Pinwheel/Collective/OrdinalCount.lean),
[Listener](../../Pinwheel/Collective/OrdinalListener.lean)
and [Stamp](../../Pinwheel/Collective/OrdinalStamp.lean)
prove the two time regions under this contract. The observer
is one actual Ready execution, with the same low-four
high-one guard. It must be primed for the first possible
event and have no subsequent START. No requirement that
successes be isolated. At each row strictly before quota
the guard is ready two ticks before the next opportunity,
with the exact remaining budget. When the last credit is
spent, the terminal hit determines the public edge within
one tick, with no earlier fall from u. Otherwise the same
invariant enters clearing and spends one credit per clear.

The decoded reply is either a zero-based index with exactly
q−1 earlier positive responses and a positive test there,
or a strictly positive deficit d with total successes q−d.
At q = N+1 the latter case is forced. The predicate alone
is known by E+5 at the latest. The full answer may require
additional data replies or the subsequent deficit edge.
These are theorem statements about digital timing. Discharging
the clock, initialization and exact event hypotheses for a
bank is a separate obligation.

## Four queries at once

[Pin program and oracle](../../scripts/collective/statistic_pins.py),
[tests](../../test/test_collective_statistics.py).
At k = 8 on 512 windows the four monitoring guards share
the two passive nets formerly read by the three echo guards.
The group vetoes no longer receive any inhibits from echoes.
Everything else, including the blank, clearance masks and
duplex transfer periods, uses the [same schedule](collective-skew.md).
The identical strobe programs ran with 119 of 224 directed
taps delayed by one tick. All times here include boot. An
index is zero-based. The ranks in the headings are one-based.

| Case | Rank 1 | Rank 28 | Rank 57 | Count | Rank 57 BUSY | Rank 57 data ready |
|---|---:|---:|---|---:|---:|---:|
| Miss | 31 | 166 | short by 1 | 56 | 7,250 | 7,250 |
| Last | 31 | 166 | 511, 00001100 | 57 | 7,237 | 7,402 |
| Prior | 19 | 161 | 347, 11110100 | 58 | 5,269 | 5,482 |

From Miss to Last one first-option approval at row 511
is enabled. From Last to Prior enable just one more, at
row 19. The two owners agree on **all** returned assignments.
Across all three executions all **704 runtime reply packets**
are identical. The requests differ, as do the timing and
the calendar facts. Each listener measures just its own
BUSY interval and can independently select from the RX data.
The count guard starts at 513, finishing at 11,810, 11,800
and 11,790 respectively. Subtract the deficit from 513.
The other ranks do not have to wait for the count.

The yes/no deadline alone is 7,237 even on Miss. An
assignment is available when the fall is seen and the full
host reply containing the selected RX index has arrived on
all the necessary lanes. The final real vote packet finishes
at 7,402. The last packet with the blank arrives at 7,650.
The host scripts do not branch. The chip bank keeps running
through clearance and RELEASE at 12,620.

### When a returned plan is valid but wrong

Two consecutive good rows force implementation 0 then 1.
On the stressed strobes, add just one extra tick to the first
grant tap, making it two. The listener selecting the **first**
row now reports row 1 with implementation 1, a valid plan at
the wrong rank. The other listeners report a shortage of one
and a total of one. The 45 runtime packets are identical.
The mixed in-budget control reads row 0 at 1,105, row 1
at 1,117 and the count at 1,129. Beyond budget it reads row 1
at 1,117 and the deficits at 1,129 and 1,139. Each resulting
timestamp belongs to a valid region.

## One listener, two START counts

At k = 12 there is one listener. Choose 40 credits and
it selects row 347, assignment 000111010000, at 5,269.
The needed RX data is ready at 5,482. Choose 513 credits
and it returns a deficit of 472 at 11,959, so 41 good
windows. [The host-frame comparison](../../test/test_collective_statistics.py)
finds just one request changed, the START on chip 84
indexed from zero. The installed words, calendar data
and sample network are identical. All **1,044 runtime
response packets** match as well. In both runs 127 of
270 taps have one tick of lag.

| For 512 rows | Four ranks, k = 8 | One rank, k = 12 |
|---|---:|---:|
| TX engines including duplex | 32 | 48 |
| Grant and returning veto guards | 24 | 36 |
| Listeners | 4 | 1 |
| Clamp engines | 4 | 5 |
| Total chips and independent host ports | 64 | 90 |
| Passive networks | 26 | 38 |
| Calendar bits including blank | 24,624 | 36,936 |
| Commands including cold installation | 896 | 1,314 |
| Total host service clocks excluding reset | 221,248 | 324,522 |
| Latest decision | 7,237 | 7,237 |
| Latest plan with assignment, if one exists | 7,402 | 7,402 |
| Cold clocks through release | 12,620 | 12,620 |
| Worst serial bits, both learn one nontrivial threshold | 9,512 | 14,267 |

A single listener at k = 8 would use 61 chips. Each
listener adds one two-word installation, START and RELEASE
and no additional shared nets here. Each non-listener
guard and clamp has 513 credits. The credit cost for
the listeners is the sum of the requested ranks. Compare
the [previous feedback array](collective-skew.md#source-results-and-decision-to-replay)
at 63 or 93 chips. There the **first** result was encoded
during clearance. Here even the 57th can arrive before the
last sample. Reaching the decision sooner does not advance
the time at which all devices can be used again.

The [serial theorem](collective-queries.md#exact-two-party-costs-for-the-512-window-family)
uses a single bit of transcript per step. With eight or
twelve simultaneous lanes each way a raw compressed table
can be exchanged in 1,189 payload steps at one bit per
lane per step, omitting framing and local computation.
The collective program here exchanges more total data,
uses many parallel engines and assumes a common timebase.
Its interesting property is that already-computed answers
are available at the input rate without an intervening
round trip. Computing or distributing the timestamps and
the local RX lookup are real obligations of listeners.

### Decision to replay

The 13 source cases used 4,912,770 chip edges. Replay
`stat_controls`, `stat_small`, `stat_plans` and `stat_large`
under the [existing runner](collective-protocols.md#replay).
Budget up to five million edges each at RTL and functional
guard-03 gates. Verify the full suite reports and the
reference trace identities. No claim about pads, clock
domains, fanout limits or physical timing follows.

## From the pins to the question

The proof now goes through the execution of the guards.

- [Layers](../../Pinwheel/Collective/OrdinalLayers.lean) removes
  the echo inputs. The only returning pulses are from demanded
  groups with neither option approved by all. A hot initial
  state vetoes the first opportunity and the final blank lets
  the last verdict out.
- [Array](../../Pinwheel/Collective/OrdinalArray.lean) connects the
  high and low wires, per-driver delays, TX schedules and masks
  to those equations. The [clearance law](../../Pinwheel/Collective/SkewLaw.lean)
  also gives *simultaneous* release of the two banks at each
  clear step, even if their balances differ.
- [Watch](../../Pinwheel/Collective/OrdinalWatch.lean) applies to
  **any** two-bank execution satisfying that law. It has no
  path back into the computation. The observer can have its
  own lags. Its second input can qualify tests individually
  if it admits the clear contacts.
- [Monitor](../../Pinwheel/Collective/OrdinalMonitor.lean) discharges
  the listener hypotheses for the offer stream. For any
  nonempty set of owners, a well-started observer with
  q ≤ N+1 has a decodable BUSY fall. The result includes
  the rank among the enabled, feasible rows, or the exact
  positive deficit. Two ordinary early strobes suffice to
  observe all rows.
- [Answer](../../Pinwheel/Collective/OrdinalAnswer.lean) combines
  that observation with any receiving owner's public replies.
  It proves a waiver or a unanimously approved choice for
  **each** required group in the returned row. For two owners,
  unfiltered, `Probe.quota` identifies the very same Boolean
  tested in [the serial theorem](../../Pinwheel/Collective/QuotaExact.lean)
  with a fall by E+5, inclusive. Specialize q to 57 or 40.
  The argument also covers q = N+1, when the Boolean is
  always false and the later time gives the total.

The origin t in these theorems is T−5. Hypotheses include
Launch, TX and RX service, pin resolution, aperture and final
command contracts. This is conditional on digital executions.
There is no general proof of their realization by the Python
host, of the trace comparator, or of a board's timing. The
result composes an arbitrary number of probes *assuming* the
read paths continue to satisfy those contracts.

## Digital replay

`stat-01` passed at clean `bda002bd`. The 13 reports match
between RTL and functional guard-03 cells byte for byte.
The original source reports agree on every shared field
apart from runner metadata (source mode and partitions).
Per implementation, 111,048 chip edges for the controls,
107,082 for small cases, 2,423,040 for the four-listener
panel and 2,271,600 for the single-listener pair. Keep
the two-tick failure as a negative control. In particular,
checking that a timestamp is legal cannot detect a
skipped event. See the [journal](journal.md#order-statistics-replay-december-30)
for digests and local receipt. This supports the program
on these digital traces, with the electrical and service
assumptions still to be tested in a system.
