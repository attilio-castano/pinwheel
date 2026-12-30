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
