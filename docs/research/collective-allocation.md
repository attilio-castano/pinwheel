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
