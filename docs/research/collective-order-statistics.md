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
