# Allocation while the requests are still arriving

Follow-up to the [order-statistic listener](collective-order-statistics.md)
at `30c2d231`. A guard with c+1 credits responds to its first
c events with a long pulse. Its terminal event gives a short
pulse. Can another engine use that difference to allocate the
first c eligible windows and forward only the remainder?

## Target and comparison

There are N distinct resources in time order. One or more
owners each supply an N-bit permission set. There are D
requesters, in priority order. Each supplies an acceptable set
and a capacity c between zero and N. Allocate each commonly
permitted resource to the first willing requester who has room.
Each requester prefers earlier resources. This is serial
dictatorship with quotas and common rankings. Compare the use
of master lists in a different matching model in
[Stable matchings of teachers to schools, §4](https://eprints.gla.ac.uk/129124/7/129124.pdf#page=6).
No priority claim on that rule. Test the unique stable allocation,
including a case where maximum cardinality would differ.

Require the requesters to receive **their own allocations** as
ordinary RX data. No host may change a request based on a result.
Try a one-credit change on a single START causing reassignment
down a long chain. Try changing a single bit of supply. Check
whether every stage can also return its first compatible resource
denied for lack of capacity, or a shortfall. Look for a conserved
quantity linking local timestamps to global availability.

Compare with an ordinary staged scan on the same inputs, an
ideal pipelined scan, raw serial and parallel bit costs, and the
price of collecting the output. Count all auxiliary ports, wires,
commands, host and clearance clocks. Credit serial decisions
only under the stated transcript model. No inference about
energy, loaded pads, physical timing, production performance
or a fabricated network. Use existing digital engines throughout.

## Proposed stage

Use three waiting guards plus one duplex port. Supply enters as
a released line at phase A. Two A guards see that same line.
One copies availability as a release at B. The other tests a
private permission bit too and drives a veto on acceptance.
Use c+1 credits for it. A third guard passes an available and
untaken resource by releasing at the next A, six ticks after B.
Use N+1 credits on each copying guard. Open guards release
permanently on completion. Does the short terminal veto disappear
in time for B, and can a duplex port recover the answer even
one request later? Try period 12 with independent paths of
zero or one tick. Use unguarded nine-low two-high cells as
periodic strobes. Include a mixed extremal delay test and try
to falsify correctness with one two-tick path.

After the N real resources supply and interest both become
unconditional. Try to drain the whole pipeline with a common
clock budget of 2N + sum(c) + D slots including pipeline fill.
Check all intermediate pulses and their terminations. Distinguish
these dummy slots from the real allocation. No input-driven
shortening of the host plan.

One local search or simulation at a time. At most two million
live cases in any search partition, four vvp workers, one
thread for Lean development. Try up to five million source
chip edges including failed attempts and up to 100,000
small pulse-level cases. Decide separately which to replay
under RTL and guard-03 gates. Fresh attempts under
`build/collective/`. Keep failure evidence. No physical changes.

## Decision to replay

All 13 [source cases](../../scripts/collective/allocation_pins.py)
agree with the [independent sweep](../../scripts/collective/allocation.py)
on award and supply, including the expected rejection in the
delay control. [Tests](../../test/test_collective_allocation.py)
also check unique stability at N ≤ 2 for two requesters, and
compare every serialized host input on the long chain.
The 3,133,086 chip edges plus 30,030 for the prototype fit
the planned source budget. Replay `alloc_controls`,
`alloc_small`, `alloc_chain`, `alloc_panel` using
[the network runner](collective-protocols.md#replay).
Budget 3.2 million chip edges per implementation for RTL
and functional cells. Check common fields against source
and compare complete suite bytes.

The 32-stage chain carries 32 offers. Stage 0 accepts
only resource 0, others i accept i−1 and i. Each has one
place except that stage 0 has zero or one. Provision the
same total credit reserve of 32. Changing only the first
claim guard's START, at chip index 34, shifts every award.
All installed words, wiring, delays, data and release
schedules stay fixed. Ten serialized input samples differ
within that one request. Of 411 runtime replies 33 differ.
This is a displacement along the priority order with no
rollback.

On 512 offers from 32 owners, each of eight requesters has
16 places. Alter one bit in owner zero's first EXCHANGE64.
This changes awards to 0, 2 and 7 and six of 576 runtime
replies. In each case requester 1 gets 10 places and every
other requester fills. The latest award vector has left its
host port by 7,729 cold clocks. The final forwarding guard
stops at 13,087 or 13,075, revealing **160 or 161** commonly
permitted windows. That guard saw neither the original
permissions nor a single real-time message about any quota.

## Conservation at a cut

Let x be the input availability stream at a requester,
including the dummy tail. Count h real openings in its first
N slots. After those, suppose g slots are unavailable and
then all are open. Initially g = 0. For interest stream w
(ones after N) and capacity c,

    ask   = x AND w
    award = take the first c ones of ask in place
    out   = x AND NOT award

An award consumes one real opening or one dummy opening,
never both. If a real resources were assigned, the new
h is h−a while the new g is g+c−a. The zero-based position
of the (N+1)st opening,

    F = N + g + (N−h),

thus **increases by exactly c**. It is independent of how
many resources that requester actually got. At depth D the
final position is 2N−H+sum(c) for H initially available.
This is the source of the supply timestamp. A stage also
knows the position of the (c+1)st compatible event. It is
the first compatible resource denied for lack of capacity,
or N plus the cumulative unused capacity up to this stage
when there was no real denial. In particular the tail is a
communication medium in its own right. Charging every dummy
clock matters.

[Claim](../../Pinwheel/Collective/AllocationClaim.lean),
[Tail](../../Pinwheel/Collective/AllocationTail.lean) and
[Spill](../../Pinwheel/Collective/AllocationSpill.lean)
prove the stream invariant, exact increment and two cases
of the extra credit. [Stable](../../Pinwheel/Collective/AllocationStable.lean)
and [Ledger](../../Pinwheel/Collective/AllocationLedger.lean)
prove the unique allocation for an arbitrary requester list.
After excluding resources assigned to higher priorities,
each compatible unclaimed real resource must have a full
quota of earlier awards at this requester. Otherwise both
sides prefer each other. The argument uses the real awards
alone for this constraint. Dummy slots are absent from the
matching. For example, if the first requester wants either
of two resources and the second only the earlier one,
with one place each, stability fills only one place. A
maximum-cardinality policy would give up that stability.

## Digital composition rule

A wire carries z at phase t when every true event releases
at t+12j+1 and every false one blocks the entire aperture
t+12j through t+12j+2. Values at other times may be arbitrary.
A second clock condition excludes spurious hits outside
the apertures. Two such lines on the same passive net
carry conjunction. Delay is modelled separately for every
directed path. The proofs allow each tap to return the
current or previous sample at **each** tick.

For an event at t or t+1, an ordinary veto covers t+5
through t+8. A terminal veto covers only t+4 or only t+5.
Seen over a one-tick path it may still veto t+6. It **cannot**
veto t+7. Consequently at phase t+6 the claim line encodes
the complement of the first c hits. An opening guard does
the opposite on ordinary hits. It releases permanently on
the last hit. Give it N+1 credits, since from its last hit
onward the logical stream is entirely ones. These two
operations receive the same type of timed input. Both cost
one guard and six ticks of phase shift.

At a stage the first A guard copies x. The second uses c+1
credits to veto its awards. B copies the conjunction of the
two releases. The next A is thus one period later, with the
same interface. Two copies of the incoming wire may see
different path delays. The requester sends its next bit
starting six ticks before A and reads its previous claim
seven ticks after the previous A, on a different veto pin.
Ignore its first RX bit. The extra transmitted one recovers
the last real award. The code uses normalized active-low RX
bits, so a one in the reported vector means an award.

For a real or dummy event j, a guard's terminal BUSY fall
is at t+12j+4 or one later, relative to the first opportunity
t of **that guard**. A and B differ by six. Stage i has A
at 352+12i after simultaneous installation, starting i at zero.
If D is nonzero, G = 2N + C + D slots suffice, where C is the
sum of capacities or any public upper bound. Zero real
supply and the exact sum need the very last B slot.
For the last guard use the actual sum, even if the provision
was larger. The formula recovers H from its observed position
j as 2N+sum(c)−j.

### Proof map

- [Tests](../../Pinwheel/Collective/AllocationTests.lean),
  [Pulse](../../Pinwheel/Collective/AllocationPulse.lean),
  [Aperture](../../Pinwheel/Collective/AllocationAperture.lean)
  and [Emit](../../Pinwheel/Collective/AllocationEmit.lean)
  derive the terminal distinction and both output types.
- [Signals](../../Pinwheel/Collective/AllocationSignals.lean)
  describes the interface and the joint gate.
  [Clock](../../Pinwheel/Collective/AllocationClock.lean)
  gets the required strobe train from a timed command, and
  shows how to take later suffixes.
  [Port](../../Pinwheel/Collective/AllocationPort.lean)
  and [Read](../../Pinwheel/Collective/AllocationRead.lean)
  connect the 12-tick TX cell and RX export to the signals.
- [Stage](../../Pinwheel/Collective/AllocationStage.lean)
  states the two raw input connections at each guard.
  [Result](../../Pinwheel/Collective/AllocationResult.lean)
  combines them into one stage rule. Its conclusion gives the
  next feed, actual local reply, all three terminal times and
  the interpretation of the claim event.
- [Chain](../../Pinwheel/Collective/AllocationChain.lean),
  [Supply](../../Pinwheel/Collective/AllocationSupply.lean) and
  [System](../../Pinwheel/Collective/AllocationSystem.lean)
  compose the rule at arbitrary depth. `system` derives the
  unique stable allocation for the common offers.
  `count` proves a BUSY edge exists, and the meaning of every
  such edge. `tight` locates the empty-supply case.

These are conditional on Ready executions, correctly issued
programs, service, clock, no restart and digital wiring
contracts. The proof permits any clocks satisfying the timing
rule. It does not prove that the Python host always meets
these contracts, that arbitrary loads fit a pad budget or
that continuous-time electrical edges satisfy the digital
assumptions.

## What was saved

| Per cold run | Chain | Panel |
|---|---:|---:|
| Owners, requesters, windows | 1, 32, 32 | 32, 8, 512 |
| Installed chips and simultaneous host ports | 141 | 68 |
| Strobe generators included above | 12 | 4 |
| Disjoint wired networks | 129 | 33 |
| Fixed one-tick paths / all paths | 132 / 288 | 75 / 134 |
| TX bits including trailing ones | 1,089 | 20,520 |
| RX bits including warm samples | 1,056 | 4,104 |
| Commands with installation | 834 | 780 |
| Aggregate host service clocks excluding reset | 204,717 | 192,420 |
| Last award data exported | 2,257 | 7,729 |
| Cold clocks until release | 2,873 | 15,257 |

A store-and-forward implementation could gather all
permissions and wants (20,480 raw bits in the panel), compute
locally, then return the awards. A work-efficient serial
sweep visits at most D requesters per resource and needs
no rollback. An ideal pipelined scan can already use one
parallel step per item plus depth and a central broadcast
can exploit compression. The raw-bit comparison is **not**
a communication lower bound. The signal protocol pays much
more aggregate service and hardware. It replaces the
input-dependent processor work, intermediate tables and
requester-to-requester handoffs by direct composition of
nearby lines. The data phase advances by one resource per
12 clocks and one stage per period. Countdown and release
can dominate reuse latency.

The fault control changes only the first requester’s award
read from one to two ticks of delay. It changes 1000 to
1100 even though *every guard's hit times and stops are
identical*. The extra award violates the one-place limit.
The local decoder rejects it. This is one detectable fault,
not a general integrity check.

## Digital replay

At clean `805666ea`, `alloc-01` passed all 13 sessions,
3,133,086 chip edges per implementation. RTL and guard-03
functional cells gave byte-identical suite JSON. The source
records agreed in all common fields excluding source mode
and replay partitions. The delay control failed in the
expected direction in both implementations. This exercises
the [allocation programs](../../scripts/collective/allocation_pins.py)
and their timing contracts in digital models. It leaves the
electrical aperture and physical fanout open.

[The next study](collective-hall.md) asks whether two
times traveling back along this chain can tell every
requester how a change in its quota affects maximum service.
