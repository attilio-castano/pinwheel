# Can the detector also vote and read?

## Test

In [the four-chip vote](collective-window.md), one listener detects a
local problem and another reads the group answer. Try eliminating the
second listener, the private latch wire, the strobe wire and the poll.
Keep offers O, needs N and one participant A on each side. Use a common
D and only one private Y per party. Ask for the same cold start, one
RX bit for every party, successful completion and no input-dependent
host schedule. Start at `1104178c` on the local branch.

Try a three-word program on each endpoint. Use the radius-one
centered data from the window test. Offset START on A to reject
the power-up high. Let it wait for D and Y high together. As its
second instruction, use a **duplex cell with one dummy TX bit**.
Post the same credit at an agreed time whether or not the wait has
already matched. The cell stalls at its boundary with D released.

Let E = 338 + 4k. A missing item is detected by E−3. With everything
covered the first match is at E. Try to reserve the bit at E+1 for
any early match, and at E+4 for the late one. On entering the high
phase of the cell, pull D low. Guard the capture on Y low, with
one strobe from N at E+4. The sampler can still see what D was
**before this participant joined the vote**. The same instruction
should vote, take the verdict, and hide the late reports. Check
whether this works under a different one-clock displacement in
either direction from every other endpoint. Deliberately shift the
credit and strobe. Account for variable completion, leakage and
receipt timing if trying to hide the cost of the extra transfer.

Follow the [local allocation](collective-protocols.md#initial-allocation)
and [pin procedure](collective-protocols.md#replay). Measure small
independent source examples first. If they agree, repeat at 31 parties
and 4,096 items, with staggered launches, a change to just one private
need, and complete host traffic. Budget 2.2 million additional RTL chip
edges and selected short gate replays after the current job. Separate
the proof of the timing rule, source replay, digital comparisons and
electrical feasibility. Keep controls and stop on unexplained
disagreement or resource pressure. No change to the device.
