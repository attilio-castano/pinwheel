# Let the answer choose the next sample

Take [the team counter](collective-teams.md#can-the-count-address-another-partys-information).
Suppose the teams want to know if there will be money
for the number of plans they can staff. Sponsors have one
decision per price tier. Nobody needs to gather the sponsor
decisions, compute a number, then send that number out as
a new request. Index their votes by **date**. The counter's
own output chooses the date of a one-bit read.

## Contract for a table

Use u=3q for q roles, R=u+4. The ordinary scan of p plans
ends at E. Choose any predicate V on 0 through p. A data
line must have value V(j) on the three raw samples

    E + R j + 5,   E + R j + 6,   E + R j + 7.

This is the whole table interface. Values at other dates
are unconstrained. A short pulse and an entire waveform
can meet the same contract. Connecting two compliant
open-drain lines computes their pointwise conjunction.

* The counter F drives enables 111 during a veto, 010
  at rest and 000 when idle. Tap pin 0 as before for
  the first working plan. Pin 1 instead stays low right
  through recovery and all extra credits in the open
  tail. In particular it cannot flash high in a boundary,
  poll or final fetch.
* Issue START with one credit on an independent receiver
  at E+1. In a single guarded stream cell wait for input 1
  high and read input 0. These are the held pin and the
  table respectively. The first eligible raw time is E+3.
* When k plans work, F first polls successfully in the
  tail at E+d, d in {0,1}. Its last fetch is at E+Rk+d+4.
  Pin 1 first opens a tick later. Another independent
  current-or-previous tap puts the observed opening
  at one of the three dates for k. The two synchronizer
  stages of the receiver delay the event and the data
  equally.

### Checked in Lean

[The hold](../../Pinwheel/Collective/AddressTail.lean)
covers every tick from E+2 through the last fetch. The
[receiver](../../Pinwheel/Collective/AddressCapture.lean)
has an event two ticks after the raw opening, one bit in
the FIFO three ticks after, and reaches completed after
five. [Its export](../../Pinwheel/Collective/AddressExport.lean)
at any accepted RELEASE after the last fetch is exactly
that one bit. A valid initial ledger is required for that
statement. No liveness claim about an unresponsive host.

[The composition theorem](../../Pinwheel/Collective/AddressLookup.lean)
gives count, first working plan and V(k) in one run.
An observer timing the receiver can also infer k. There
is no confidentiality guarantee. The proof assumes the
executions, wiring, launches and table. It allows the
path delay to vary from one sample to the next within
the specified digital range. None of this establishes
electrical margins or speed on a board.

## What does the table itself cost?

Keep the [assigned limits](collective-teams.md#can-the-count-address-another-partys-information).
In addition to the single veto and periodic parity tests,
try replacing consecutive vetoes by a single solid stream.
With R ticks per credit this should code any nonempty
interval of forbidden counts. Seek a lower bound for that
restricted compilation, including skipped labels. As a
second test let each of several owners choose a *range*
of admissible counts. Can we read the intersection without
comparing any endpoints in a processor? Compare one date
and one duration per veto with fixed commands and only
timing under local control. Count extra nets, wait time,
aperture and the price of assuming a common origin.

### Three ways to supply a table

Below a source starts at its first driven **pin** tick,
two ticks after its successful START command. Set
A(j)=E+Rj. Intervals are half open unless marked otherwise.
Each period must fit the actual duration and count fields.
The proofs apply to all runs satisfying the stated lengths
and launches. They do not create a host able to launch
before boot.

1. [One private veto](../../Pinwheel/Collective/AddressMask.lean)
   sinks [A(j)+4,A(j)+7] inclusive for rejection, or the
   same four clocks before E for approval. Use any number
   at any address. The result is unanimous approval there.
2. [Solid intervals](../../Pinwheel/Collective/AddressBand.lean)
   drive both phases low at stride R. Start at A(a)+2
   with b−a credits to reject [a,b). With **fixed p+1**
   credits start at A(b)+2 to impose count < b. End at
   A(a)+2 by starting R(p+1) ticks earlier to impose
   count ≥ a. Both tests use the same word and packet.
   Even a=0 leaves E+2−R(p+1) = 126+p(u−2)
   ticks to place the start. The late stream can extend
   the total service deadline by roughly pR.
3. [A periodic source](../../Pinwheel/Collective/AddressWheel.lean)
   selects a cyclic interval of residues. Sink for cR
   ticks, release for (m−c)R, repeat. Start at E+3−dR.
   Address j reads high exactly when (j+d) mod m ≥ c.
   Use at least 1+⌊(p+d)/m⌋ periods. With c=m−1 and
   d=m−1−b this tests j mod m = b. Odd batch sizes
   use m=2, c=1, d=0. The physical low length field
   in clocks is cR−1 because of the boundary tick.
   The legal durations require 2 ≤ cR ≤ 257 and
   1 ≤ (m−c)R ≤ 256. Feasible starts and counts still
   matter. To shift by a private d with fixed packets,
   budget for the largest d.

The combinator `Address.all` takes any family of tables
and returns their pointwise conjunction on one net.
For example one owner supplies the minimum worth funding,
another the maximum affordable, and a third insists on
a whole number of batches. Their intersection gets
evaluated at the endogenous count. No endpoint, division
or query packet passes through the receiver. This costs
an independent host schedule per source.

### Exact cost with solid drives

The number of required connected low intervals equals
the number of **runs of false** among V(0), …, V(p).
For [necessity](../../Pinwheel/Collective/AddressCost.lean)
pick only the middle sample of each slot. Every change
from high to low, including initial low, consumes a new
driver. The sequence of tap dates is nondecreasing even
when delay varies. No single driver can return for a
second fall. This argument allows multiple drivers to
share an aperture and imposes no upper bound on pulse
duration. It concerns tables correct at every address.

For [sufficiency](../../Pinwheel/Collective/AddressRuns.lean),
open a veto at each fall and end at the next true slot
or p+1. The corresponding solid rectangles tolerate the
full uncertainty. The interval stream above realizes each
when it fits. The zero-source case is the open line.
For odd parity the exact count is ⌊(p+2)/2⌋ solid drivers,
six at p=10. A single periodic driver suffices. This
distinction is about waveform cost. It makes no statement
about the cost of a software parity operation.

## An address nobody sends

[The executable network](../../scripts/collective/address_pins.py)
keeps the two original outputs. Each participant in the table
uses only its local program and launch time. The additional
receiver exports **one data bit**. Nobody needs to read the
two earlier BUSY times to choose its input. In this test
a host with a clock can still observe them. This protocol
does not hide the selected address from such a host.

### Source measurements

Use the [same 480 volunteers](collective-teams.md)
on ten plans with 24 roles each, two volunteers per role.
All directed taps have the one-tick lag. Add one receiver
and one periodic source testing odd parity. Keep their
programs and fixed service dates through both trials.
Times are indexed from cold reset except the START offsets
relative to the end of the 736-tick upload.

| Observation | Original | One more volunteer |
| --- | ---: | ---: |
| Chip 50 START offset | 98 | 176 |
| First complete plan, zero-based | 9 | 0 |
| BUSY fall of first-plan reader | 2,330 | 1,016 |
| Complete plans | 1 | 2 |
| BUSY fall of counter | 2,477 | 2,553 |
| Selected raw sample | 2,479 | 2,555 |
| BUSY fall of table reader | 2,483 | 2,559 |
| Exported RX data | 1 | 0 |
| End including fixed service | 4,212 | 4,212 |

Both runs need 486 chips, six passive nets, 485 directed
taps, 2,432 commands including installation, 974 run-time
replies and 595,846 aggregate host transaction clocks.
No TX payload. The one changed launch is the only
difference among all host stimulus dates and frames.
Only the read reply of chip 484 differs, in its data bit
and consequent checksum. The 76-tick difference in
arrival chose a different phase of the periodic source.
This costs two chips and two passive nets over the
[plain counter](collective-teams.md), including an
independently scheduled host for each extra device.
A host with both a counter timestamp and a local parity
instruction could skip those extra devices. It would
need access to more information for a private table.

### Controls and costs of private rules

* With four plans and count two, approving tier two
  changes the bit. Approving tier three as well does
  nothing. Keep only tier two approved and staff a
  third plan instead. The bit is now zero. This checks
  both directions of the selection.
* With seven plans, four complete, the network reads
  the conjunction of count ≥ 4, count < 6, and count
  congruent to 1 modulo 3. One owner at a time can
  move its limit to 5, its ceiling to 4 or its
  remainder to 0 and individually veto the answer.
  All four tests use 22 chips, the same 112 command
  frames and 2,031 wall ticks.
* On that same count, the odd predicate returns false
  using either one periodic driver, four solid runs or
  eight private slots. Total chips are 20, 23 and 27.
  The periodic schedule takes 1,972 wall ticks against
  1,951 in the other two runs. Fewer drivers need not
  finish earlier.
* The last safe delay samples a rejected tier at
  915. Move only the tap from F's pin 1 from one tick
  to two. At 916 the receiver silently reads approval.
  The count and winner agree. This demonstrates the
  necessity of the sampling margin for this table.

[The unit tests](../../test/test_collective_address.py)
include all 128 fixed delay assignments on the seven
taps of the one-plan private board, both offers and
both nonconstant tables. Each combination of offer and
table sees all three possible sample times. They also
compare solid and private implementations of every
Boolean table through five plans at every address and
both common lags. The receiver prediction checks all
three dates at **every** entry, including entries
the particular run skips.

### Replay decision

Source-only passed all 18 cases, including the deliberate
incorrect answer. Compare with RTL and guard-03 functional
cells, one replay at a time and at most four simulators.
Allow 4.7 million edges per model. Require byte equality
between replay reports and equality against all stored
source fields except mode and partitioning. Use the
[standard runner](collective-protocols.md#replay) with

```text
--suite address_controls --suite address_private --suite address_rules --suite address_scale
```

These are discrete pre-edge tests. Physical pull-ups,
clock distribution, host synchronization, slew, power
and board behavior are outside this check.

### Outcome

All **18** sessions including the one-tick timing error
matched the [source measurements](#source-measurements)
on RTL and on guard-03 functional cells, with 4,666,780
chip edges per model. The RTL and gate reports were
byte identical. Every pilot field matched after excluding
the run mode and partition sizes. See the [local receipts](journal.md#an-answer-addresses-another-vote-december-31).
The gates used zero delays. Neither the delay injected
at a tap nor the phase assumptions constitute an
electrical model.
