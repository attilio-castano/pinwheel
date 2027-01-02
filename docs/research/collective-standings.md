# Every member learns its own rank

Can a common wire sort the distinct priorities
and at the same time give each participant a
different answer, without a host following
the comparisons? Try using **the position of a
silence** to choose which answer a member wants.
A port may want its global rank, while another
wants only its rank in a range of priorities.
Tie all participants at the same priority.
Charge the shared data wire, both strobes,
the private pins and every host port separately.

An application is a set of controllers offering
a service. One area can volunteer many copies.
First ask whether enough **different** priority
classes are available. At the same time each
controller needs to know when it should take
over. A common priority prefix can mean a region.
Two devices with the same priority might want
different local answers.

There is precedent for bitwise contests in
[CAN arbitration](https://www.ti.com/lit/an/sloa101b/sloa101b.pdf#page=4)
and for [sorting on broadcast channels](https://ftp.cs.ucla.edu/tech-report/198_-reports/850002.pdf#page=3).
Here the target is a timing program on
[the tested contacts](collective-reciprocity.md#a-slot-with-two-decisions).
The private answer should follow from a pair
of guard balances even with no direct record
of the order or values at that port.

## The proposed program

Apply a load slot. Everyone offers A. Only
an absent participant drops on A. Then repeat
the same d+1 slots k times. d is the key width.

* **Compare** from most to least significant.
  A one offers B. A zero offers A except at
  marked positions, where it is silent. Only
  a high B presence removes the zeros. Their
  detectors now renew in the **late** phase.
  Keep both markers.
* **Retire** by having every remaining contender
  offer A. Set the early drop on every port.
  Keep only the early marker. Live winners
  leave together into the **early** phase.
  The late losses hear neither B nor its marker
  and return at once. Earlier winners and absent
  ports stay in the early phase. Repeat, without
  a blank, reset, branch or reprogramming.

The asymmetry is deliberate. An early loss at
tick 5 can fall through to a B pulse, but a late
loss cannot see the earlier A pulse again.
Swapping A and B everywhere is a negative control.

The B samples should give the winning word in
each round. A at retirement distinguishes an
empty round from a winner with value zero. Set
each meter mask to neither side in a comparison
(a constant one), to A at retirement and to
both sides in the load (zero). The address should
be d·k plus the number of nonempty rounds.
Use a single RX to ask a policy of this address.

## A second use for an apparently redundant offer

For N slots, let R and D be the private relay
and detector hits. Let Z count slots where the
participant was **live at entry and silent**.
The relay fires for every other live entry. The
detector fires for every muted exit. This suggests
a telescope, valid for arbitrary duplex programs.

    R + D + Z + muted(start) = N + muted(finish).

This should give a local programmable counter
for free in an already running program whenever
one offer can be omitted without changing the
useful transition. Charge instead for any
synchronization, extra drives and drains.

For rank, mark the **first zero** in each
repetition. A still participating member cannot
lose on any earlier bit, so every round until
it wins, inclusive, costs one silence. Its
later rounds cost none. An all-ones member
wins immediately and never needs a silence.
A participant which is never selected pays k.
This avoids a dummy silent slot every round.

Let R' = N−R and D' = N−D be decoded from the
two HALT dates with their known origins and
steps 4 and 12. Predict, for k positive,

| Condition | Local result |
| --- | --- |
| D' = 0 | Absent |
| D' > 0 and R'+D' = N−1 | First, all ones |
| D' > 0 and R'+D' = N+r−1 | Selected at dense rank r, for 1 ≤ r ≤ k |
| D' > 0 and R'+D' = N+k | Outside the first k distinct values |

Dense rank is one plus the number of **distinct**
greater active keys. k+1 is the last returned
code even for a much lower priority.

### What else should fit?

Move the marked silence to the first zero *after*
a local prefix. A higher winner outside this
prefix beats the member before that silence.
A winner within the prefix cannot beat it any
earlier. For a complete sort, expect the rank
**within that prefix** at the same cost. With
several marked zeros, predict an additive count
of prefix agreements with all earlier winners
and the member's own tie class.

A separate, never-selected A speaker could keep
A constant during every comparison. Disconnect
it from both drop masks, make it silent at
retirement and keep it live in the load. Now
changing which counter is read might not
change **any public sample**. Check drain
leakage too. This is an equality comparison on
specific traces, not a confidentiality guarantee.

### How much state matters?

Try to force three different futures for one
and the same participant at the same instant
with identical local data. One bit of residual
state cannot distinguish an old winner, a
temporary loser and a continuing contender if
all three have different future duties on the
same subsequent observations. Check two-bit
keys and three rounds under the comparison
cover above. This would give a small state
requirement at this interface, subject to
precisely what an alternative port must emit.
Compare with any method of computing rank.
Do not assume those alternative methods need
to implement the same per-slot rule.

## Limits and first checks

Start at `4f75d179`. Use one Lean thread on
the unmodified Ready semantics and apply the
[existing resource limits](collective-reciprocity.md#limits)
to subsequent abstract checks. Use fresh
`standing-*` or `standings-*` tags. Keep
device tests sequential with the earlier
digital replays. Check all small rosters,
disabled members, all zeros, all ones, ties,
empty rounds, reversal of phase roles and
early marker failures. Compare against
independent sorting and against the two raw
completion clocks. For a larger test choose
64 members with distinct six-bit keys and
ask for 64 ranks. Change only the eligibility
of the highest key. Expect all 64 private
reports and one RX data bit to change. Budget
the public trials and negative controls here
after checking the raw results. Use no other
hardware, layout or external services.

## What the balances can say

The one-slot invariant [one](../../Pinwheel/Collective/StandingsSilence.lean)
is that the relay spends, a live port deliberately
stays silent, or it was already muted. Exactly
one of these holds. The detector spends exactly
when the port *leaves* the slot muted. This proves
the telescope above, including for arbitrary
duplex actions.

[The bit law](../../Pinwheel/Collective/StandingsDigit.lean)
has no hypothesis about which zeros are marked.
[All winners survive](../../Pinwheel/Collective/StandingsWinner.lean)
a scan. [Retirement](../../Pinwheel/Collective/StandingsRetire.lean)
removes exactly them. The [sorted reference](../../Pinwheel/Collective/StandingsRoster.lean)
appears only in the specification. The ports
receive the same bits every round, with arbitrary
new marking choices.
[Standings.sorted](../../Pinwheel/Collective/StandingsRead.lean)
decodes the first k different active keys, with
no padding value needed.
[Standings.selected](../../Pinwheel/Collective/StandingsMeter.lean)
gives the predicted address for every roster.

Each real port can also install a local charge
rule. If the cost of its live scan depends only
on its instructions and the winning value, then
[Standings.fromBalances](../../Pinwheel/Collective/StandingsAccount.lean)
sums the charges at winners down to the local
key, stopping early at k. This is a programming
interface. Prove the single scan and alignment
conditions once for a new rule. It then works
for any number of rounds. Charge rules remain
subject to what a scan can realize.

For example, [mark the first zero](../../Pinwheel/Collective/StandingsMark.lean)
every round. [Standings.privateRank](../../Pinwheel/Collective/StandingsRank.lean)
proves the table above. Decode 0 if D′ = 0,
otherwise max(1, R′+D′+1−N), using signed
arithmetic before the clamp. The bound also
covers zero rounds and zero-width keys.
[An absent member](../../Pinwheel/Collective/StandingsInactive.lean)
has R′ = N−1 and D′ = 0 exactly. Its long
relay drain can serve a second purpose.

### Compile a truth table into missing pulses

Suppose a port wants to act only at ranks 2, 3
and 6. Mark rounds 2, 4, 6 and 7, the changes
of the desired bit starting from rank 1.
If it wins fifth it paid twice, so keep the
initial false value. If it wins sixth it paid
three times, so toggle to true.

In general store the first answer, the number
of changes through rank k, and the answer for
overflow at k+1. The run only needs **parity**
of V = R′+D′+1−N to toggle the first answer.
If V exceeds the stored number of changes
return the overflow answer. Handle absence
first. [Standings.programmable](../../Pinwheel/Collective/StandingsChanges.lean)
proves this for arbitrary independent tables
at every participant, including the all-ones
exception. No table reads or comparison
tracking during the run. Someone must still
form the changes, supply the marks, timestamp
the two finishes and implement this small
decoder. If a local lookup is free it is
simpler to read rank and index the table.

These are Lean results on the slot semantics.
Local builds `standings-proof-01..12`.
Next ask what **all** the silence programs can
distinguish. Can they recover a histogram of
where earlier winners first differed? Can they
ever tell apart two sets of greater priorities
with the same histogram? Keep the charge for
each guard separately, including retirement,
and compare even when the marks may vary on
each repetition. Stay within the proof budget
above.

## One local program per member

[Standings.combine](../../Pinwheel/Collective/StandingsBoard.lean)
lifts a specification of each local pair of dates
to one public execution. Use the same priorities
and the same number of rounds. Compose by taking
**only the local marks** of each template. No
new slot or timing correction is needed.
[Standings.independent](../../Pinwheel/Collective/StandingsWeave.lean)
preserves both local balances, even for a member
outside the first k. This makes a useful programming
rule. Specify each client as if the whole room
would use its template. The public sorted prefix
and count policy stay available in the combined
program. This contract says nothing about
incidental A pulses during comparisons.

The timing hypotheses are those of
[Duplex.physical](../../Pinwheel/Collective/DuplexPolicy.lean).
For N = k(d+1)+1 slots there is one more clearing
slot. The relay and detector **fetch** dates are

    T + 4R′ + 4       E + 12D′ + 4
    T = start + 12(N+1)        E = T + 4N + 14.

The BUSY fall is one tick later. Policy address m
is available at T+6+4m, with the specified RX path
lags. Only that last read allows the independent
one-tick link ambiguity in this theorem. The
inputs, installation, wiring and final levels are
hypotheses. It does not establish that running
ordinary host code reads the dates this precisely.

### What can all the local programs distinguish?

After a complete sort, let H(r) be the number of
winners through my own victory who have the same
key as me after ignoring the low r bits. In other
words **my dense rank in that prefix**. H(0) = 1,
H(d) = my dense rank. The successive differences
count the higher classes whose first differing bit
is at that position.

* [Standings.localResult](../../Pinwheel/Collective/StandingsRegion.lean)
  returns H(r) by marking the first zero within
  the last r bits. Even if there is no such zero
  the ordinary decoder is correct, since then I am
  first within that prefix.
* [Standings.measured](../../Pinwheel/Collective/StandingsWeight.lean)
  counts one for every chosen zero at whose start
  the higher bits still agree. With fixed marks
  across rounds Z is therefore the sum of H(r) for
  the marked zeros, counting the current bit among
  the r. [Standings.detectors](../../Pinwheel/Collective/StandingsVisits.lean)
  counts the live comparisons, plus the load, even
  when k is small. For a complete sort this gives
  D′ = 1 + H(1) + … + H(d). The balances also
  determine the total number of bits compared
  without logging comparison outcomes.
* [Standings.classify](../../Pinwheel/Collective/StandingsInterface.lean)
  compares two sets of active ports with the same
  labels, holding this member active. **All** marks
  in all rounds, even changing from round to round,
  for all k, give identical pairs of local dates
  exactly when H is identical. Each column of the
  [agreement history](../../Pinwheel/Collective/StandingsHistory.lean)
  consists of failures followed by successes. Its
  count and length determine the whole column.
  The fixed marks already test enough. Observing
  the public line gives more information.

Example for key 001. Active sets {001, 010, 100}
and {001, 011, 111} are indistinguishable at
these two local clocks. In either case H from
r = 0 through 3 is (1, 1, 2, 3). The corresponding
winning words certainly differ.

Builds `standings-proof-13..24` include the more
general clipped detector law replacing the initial
selected-only version in builds 17 and 18.
Try to sharpen the classification to a fixed
budget of k rounds. If a port has not yet won,
append its own key to the list of observed winners
for its local reference. Test whether this small
change of convention makes every rank formula
and the exact observational limit still work.
Keep the same proof scope.

## A fixed budget suffices

Take the first k winners. Remove any below the
local key. Add the local key if it isn't already
there. This [reference](../../Pinwheel/Collective/StandingsProvisional.lean)
has length min(rank, k+1). Simply compute H on it.
[Standings.law](../../Pinwheel/Collective/StandingsEstimate.lean)
identifies the result as one plus the number of
strictly greater values in the first k with the
same prefix. [Standings.probe](../../Pinwheel/Collective/StandingsEstimate.lean)
shows the old mark and decoder return this value
on a waiting port too.

[Standings.horizon](../../Pinwheel/Collective/StandingsHorizon.lean)
gives both directions of the earlier classification
for **each fixed k**, including k = 0. All d+1
prefix questions, asked separately in programs of
that length, distinguish exactly what all the two
clock tests of that length can. In particular,
injecting one missing local key is a change of
specification only. No extra round occurs.

Local builds `standings-proof-25..27`. For a port
that must assess other people's results in every
round, remove retirement at that port entirely.
This motivates [assignment by timing](collective-assignment.md).

## First checks

At clean `6c51d11e`, `standing-unit-01`
passed six tests. `standing-slots-01`
checked all 256 subsets by nine horizons
including zero with 32 provider roles per
case, a total of 73,728 balance comparisons.
For each key and horizon it compared the
clock changes available from each possible
single silence with the vector of prefix
ranks. Both directions held across 450
classes in the aggregate.

`standing-pulses-01` checked twelve raw
guard runs at 2,767,696 port-ticks, including
the [assignment monitors](collective-assignment.md).
The 64-member pair gives samples 7,195
and 7,199 relative to the raw origin. RX
goes from zero to one. `standing-faults-01`
also found the predicted phase asymmetry.
Swapping sides turns address 6 into 5.
Dropping one renewal changes 5 to 6 on
the disabled case, 6 to 5 on the temporarily
muted case. Prematurely retiring a listener
leaves address 21 unchanged but changes its
private clocks. Of 81 combinations of four
path offsets in {0,1,2}, 18 passed. A late Y
breaks the public wave in 54, X delayed two
fast clocks with Y on time breaks the policy
or address in the other nine. The successful
offsets outside the stated guarantee are for
this one word alone.

### First pin budget

Use the [existing source and replay limits](collective-arbitration.md#replay-decision).
From the verified joined boot driver, try
`standing_small`, `standing_trio` and
`standing_controls`. Retain the four
program errors above and include separate
shifted samples. Budget 1.5 million source
chip edges. Then try `standing_rank` with 64
providers and no cover. Budget 7.6 million
edges. Predict 449 active slots and 14,435
elapsed slow ticks including boot, release
and full service. Require the single private
data edit at bit 61 of port 63's first packet,
64 changed ranks and the RX bit as the only
response data difference. Verify the drain,
markers and unused data lane as well. Stop on
any discrepancy and schedule the full replay
only after comparing these cases.

### Connected pilots and replay decision

The [driver](../../scripts/collective/standing_pins.py)
compared full pin responses against one
simultaneous source execution, with the slow
sample 350 clocks after its raw coordinate.
All twelve unshifted positive cases also
match the earlier raw bus digests, ranks,
listener fees and results, winner sequences
and dates. Retain the four damaged programs
with their good partners and all four delay
experiments.

| Source attempt | Commit | Sessions | Chip edges |
|---|---|---:|---:|
| `standing-source-01` | `3f9690e4` | 20 | 1,289,060 |
| `standing-source-02` | `f5a0aaf0` | 2 | 7,551,926 |
| `standing-source-03` | `f5a0aaf0` | 2 | 5,479,758 |

The last used the same source driver with
unrelated proof development in progress.
The 64-port pair takes 4,791 commands,
1,185,198 local host service clocks, 240,175 TX
bits and 14,435 elapsed slow ticks each.
One data bit changes all 64 ranks. RX
changes from zero at 7,545 to one at 7,549.

Use these same five suites at a clean head,
`standing_small standing_trio standing_controls
standing_rank standing_market`. Allow 14.4
million chip edges each for source regeneration
and each digital cut, under the
[existing replay limits](collective-arbitration.md#replay-decision).
Require all three pilot comparisons, 24
sessions, 14,320,744 edges and trace
`a4d1a482aba7b34ce38ba6fa77125adf9da4325c2004ce1807eb568455f7c2f2`.
This tests the two ranking conventions, listener
output and the controls, including the case
where only the private clocks are wrong.

### Replay at both digital cuts

`standing-01` at clean `8d02faf3` passed.
It took 4,913.495 seconds. All 24 sessions and
14,320,744 edges per model matched the expected
trace and all three pilots as specified. The
RTL and functional gate reports were byte-identical,
result digest
`f15b54bff10beda49c63028e1b64caea46c7e085bd006fa87356094685c1f109`.
This includes the pair with different local clocks
and the same public answer, the 64 changes of rank
and the [simultaneous assignments](collective-assignment.md).
Read the dates from the recorded digital edges.
There is no measured load tolerance for these nets.
