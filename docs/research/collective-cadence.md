# Can alignment be tested by the bus itself?

Take the [slot scheduler](collective-blocks.md).
C is the total number of open slots. M(k) is the
longest usable subsequence with successive slot
indices congruent to 0,1,2,… mod k. We predict a
GCD test and an exact minimum repair cost C−M(k).

## Predictions before testing

On a shared calendar compare C−M(k) with a fixed
allowance b. Explore whether multiple comparisons can
return a **single RX bit** without host participation.
The sender timing, receiver launch and funding of
each observer must be independent of the data. Charge
the deadline, pin fan-in, timestamp slack and host
packet counts. Compare with separate observers and
a central calculation on the raw calendars.

1. End with at least k guaranteed open slots. No guard
   should retain any incoming phase. Let e be the first
   sender's idle lag, 0 or 1. Every guard should start
   a dense drain at exactly t+4W+e. Require spare
   credits at input end. This changes which blackouts
   count. Even the final one must meet the test.
2. Give the fast observer stride four with LOW 1 and
   N credits. It enters HALT fetch at x=t+4N+4C+e.
   Give each slow observer stride 4k, N' credits with

       D = kN'−N−b,   1 ≤ D < k,
       LOW = 4D−1,   HIGH = 4(k−D)−1.

   Here LOW and HIGH are **cycle counts**, each 1 to
   256. The encoded fields subtract one. Relative to
   LOW 1 the final wake advances 4D−2 ticks. Hence
   expect a fetch at

       y = t + 4N + 4(M(k)+b) + 2 + e.

   For k ≤ 64 this works whenever N+b is nonzero
   modulo k with the next multiple giving sufficient
   credits. Check the boundary of that restriction.
   The comparison is against the cost on the word
   **including** the open tail.
3. Pin 1 is undriven throughout the run and driven
   low in idle. x+1 and y+1 should be the first
   lows. Arm a one-credit RX for the first low of
   the fast pin and read the conjunction of all
   slow pins at that time. Require separate current
   or previous samples on every tap, even if lag
   changes over time. At allowance or better expect
   y ≥ x+2. With excess loss expect y ≤ x−2.
   Thus high should mean all tests passed.
4. Compare lossless operation at k and d to the
   corresponding LCM. Try joint rates beyond an
   individual guard's range. Also test cases where
   the minimum repairs for different clocks conflict.
   Include a one-slot violation, exact allowance,
   no open data, a changing GCD with identical sum,
   and a stress test of the separation assumption.

## Scope

Use the [existing investigation limits](collective-protocols.md#initial-allocation).
Allow 15 minutes of single-thread search and 60
million raw guard ticks on the host. First derive
and check the recurrence. Allow 8 million source
chip edges after choosing cases and checking for
conflicts with other runs. Record the initial results
before deciding on any RTL or gate validation. No
physical estimate or device change.

## The cost is exact

[clean](../../Pinwheel/Collective/CadenceRuns.lean)
compares with the GCD of the consecutive veto counts
ending at each open slot, starting from zero. It uses
the convention gcd(0,0)=0. Induct with n pending
vetoes and eligibility q such that k divides n+q.
A veto rotates the phase and increments n. An open
slot is kept exactly if k divides n. Otherwise the
suffix cannot compensate for the loss.

Allow a repair to close any set of open slots, keeping
the calendar length fixed. Leave the final run of
vetoes after all surviving grants unconstrained.
[minimum](../../Pinwheel/Collective/CadenceRepair.lean)
proves for every b that the calendar admits a repair
of cost at most b with aligned runs exactly when C−M
is at most b. The construction keeps the eligible
opens. The lower bound lifts any service on a repaired
calendar back to the original one. [simultaneous](../../Pinwheel/Collective/CadenceRepair.lean)
proves the composition law. One repair serving two
periods must serve their least common multiple and
conversely. How much could independent prices have
hidden? See [the joint loss experiment](collective-repair.md).

## A timing interface for another guard

[Edge.signal](../../Pinwheel/Collective/CadenceMarker.lean)
uses pre-edge levels. A marker pin on a listening
guard is released through the final HALT fetch,
then sinks in idle. The edge holds through a RELEASE
provided there is no new START. The proof reuses
the [last fetch calculation](../../Pinwheel/Collective/GuardFlight.lean)
with an arbitrary LOW duration and follows the
remaining credits to completion.

[Padding](../../Pinwheel/Collective/CadencePad.lean)
proves the last k logical opens keep at least one
credit in reserve for a guard with kN ≥ W. It also
proves their raw trace ends with 4k consecutive
misses, sufficient to reset **every** incoming phase.
A single tail suffices for all smaller strides.
[The earliest sender](../../Pinwheel/Collective/CadenceTogether.lean)
then determines the common residual e. If all sends
start late, the final spare clock of the last TX
symbol is still open. Any on-time send makes the
idle match immediate.

With accepted starts, exact taps to the observers,
the votes and idle states above, `synchronized`
gives the fetch time exactly

    t + 4kN + 4M(k) + e − (LOW−1).

This is valid even if the input finishes between
frame boundaries. Initial eligibility must precede
or coincide with t. These conditions do not yet
cover the receive connection from the marker pins.

## Autonomous threshold conjunction

Give the fast guard N ≥ W positive credits. Choose
the slow guard's credit count m and encoded LOW
field l to satisfy

    4km = 4N + 4b + 2 + l.

The [bias lemma](../../Pinwheel/Collective/CadenceOffset.lean)
shows the slow marker turns on at least two ticks
**after** the fast marker when the required repair
cost is at most b. It turns on at least two ticks
**before** otherwise. D in the construction above
is the distance to the next multiple of k. With
this choice of fast guard, k up to 64 and no added
instructions, l must equal 4D−2 and the high field
4(k−D)−2. Both fit iff 1 ≤ D < k. The slow guard
automatically has enough credits under these premises.

[decideAll](../../Pinwheel/Collective/CadenceBoard.lean)
takes any number of these tests at any representable
rates. Arm the one-bit receiver with START accepted
at t+1. Trigger on the first low on the fast marker's
return. Read the line shared by all the slow markers.
Return taps may independently select the current
or previous sample at each tick. The precursors
are the same accepted starts, occupancy assumptions,
exact data taps and common tail as in `synchronized`,
plus the receiver configuration and no restarts of
observers through the last possible sample.

[The capture](../../Pinwheel/Collective/CadenceReceiver.lean)
is at x+1 or x+2 in raw time. It gives one RX event
two clocks later, one bit queued at +3 and completion
at +5. That bit is high iff **every** inequality
holds. The [same export proof](../../Pinwheel/Collective/AddressExport.lean)
as the lookup uses a valid ledger and a subsequent
accepted RELEASE. This is a conjunction of prices.
Tests of two individual periods concern separate
possible repairs. Include the LCM observer to check
the price of one common repair. The theorem does not
emit the repaired calendar or guarantee a working
host, electrical fan-in or throughput.

## Pin comparison plan

Keep the eight-million edge source allocation above.
Use two-word images. Launch the senders with
[ordinary four-clock service](../../scripts/collective/bank.py),
skew each privately zero or one tick, and give RX a
fixed later START at the date giving command acceptance
one clock after nominal first data. Compare all inputs,
all enable waves from first data, all stops, raw sample,
RX queue export and packet history through release.
Use an input-independent drain bound. Compare the
decoded decision directly with loss on the original
ballots. Keep any failed setup and revise the case
before continuing.

* Period three, N=17, W=12, no permitted loss.
  Start with three vetoes or just two. Predict
  y−x=+2 or −2. Test all four pairs of one-tick
  cable choices, plus an extra tick delaying the
  reference when on budget and three ticks delaying
  data when over budget. The first should return a
  silent false negative, the second a false positive.
  Include a fully closed payload followed by opens.
* Three groups of 13 plus three opens at N=43.
  Compare maxima (6,12,6) and (8,8,8) with sum 24.
  Query simultaneous alignment at two and three.
* Use both [joint loss pairs](collective-repair.md#demonstration).
  Append one open slot for periods 7,8,56 or 24 for
  3,4,5,60. Use N=166 or N=238 and b=1 throughout.
  The fast fall and all but the last slow fall should
  be unchanged. The highest period alone should flip
  the returned bit. Repeat without the last guard to
  test the separate decision.
* Go beyond an individual guard. Check a common
  multiple of 61 and 64 by using both at allowance
  zero. LCM 3,904. With eight senders and N=7,943
  compare two blackouts of 3,904 against one of
  3,903 and one of 3,905. Each occupies a 3,969-slot
  frame including at least 64 open positions. Keep
  the number of opens, pin assignments and all host
  schedules fixed. Check cable opposite corners.

These are logical nets. If several markers share one
wire their tap delays are independent in the model.
The bank checker treats cold installation separately
because outputs already drive the idle values then.

## What the bit distinguished

The simultaneous [source tests](../../scripts/collective/cadence_pins.py)
compared the predicted hits and exported bit on actual
two-word programs. With a fixed three-net setup the
two sets of private maxima both have sum 24 and give
18 available slots. At sample 584 one passes both
divisibility tests, the other needs three additional
closures at period three.

| Periods | Grants | Separate losses | Joint losses | Sample | Joint fetches |
| --- | ---: | --- | --- | ---: | --- |
| 7,8 | 58 | 1,1 | 1 vs 57 | 1,236 | 1,236 vs 1,012 |
| 3,4,5 | 145 | 1,1,1 | 1 vs 121 | 1,872 | 1,872 vs 1,392 |

For each pair **all** stops and replies match when
only the separate tests are used. Add one observer.
Its marker alone changes between the two ballots,
selecting opposite answers at the very same sample.
They are identical through the private host responses
except the receiver's single datum and checksum.
The LCM observer decides what a collection of
individually exact bills has lost.

At 61 and 64 the joint zero-loss test uses the two
separate guards. Their periods together enforce
divisibility by 3,904. Moving two veto bits between
the 3,969-slot frames keeps 130 grants and sample
32,631 (32,632 in the other cable test). The repair
bills change from (0,0) to (61,64). Just the exported
bit and checksum change in 1,026 replies. Each case
uses 63,504 total TX bits, one RX bit, 1,062 host
commands on 12 devices and 65,351 wall clocks
including installation and release. A collector
receiving the resolved calendar could test the GCD
in one pass. If all participants could locally send
just one interval the cost comparison would change.

The 3-veto test returns a false negative with
two ticks on the clock wire, and the 2-veto test
a false positive with three on data. Both have
successful host traffic. This is a timing contract,
with undetected errors outside it.

### Replay decision

`cadence-source-01` gave 25 sessions and 3,460,352
edges. Expected trace digest
`daaf1432aafc1f354f409bdfc6f22777ec52f4901b946545c99bf273147e058d`.
Select `cadence_controls cadence_maxima cadence_joint
cadence_scale`. Allow 3.5 million edges each on RTL
and the same guard-03 functional gates plus their two
fresh source generations. Require agreement with the
source observations and identity of the model reports,
including both silent errors. Keep the same number of
simulators, limits and physical scope.

The [shared-net optimization](collective-protocols.md#decision-on-shared-nets)
changes the identity of the source driver between
the initial pilot and the two replays. Check that
digest separately against both versions. Keep every
other comparison and the trace digest unchanged.

### Both digital replays

`cadence-01` at clean `81d2698e` matched the
predicted digest and all 3,460,352 chip edges
per model. All 25 cases matched their pilots
with the driver check above and the two metadata
differences for replay and partitioning. RTL and
guard-03 gate reports were identical (SHA-256
`651d2cde29da63943239246ca0db8dd01d4225a44b7eed1c4049d2dbd7a95170`).
This reproduces the joint decision and both silent
timing failures at both digital cuts.
