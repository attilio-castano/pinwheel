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

## The same cell can vote and read

It works with a longer wait than the first proposal. Keep three
words on each of three chips per party. Connect O's output 0 and
A's output 1 to D across all parties. Connect output 2 of both
O and N and output 0 of N to the private Y. Feed D and Y to
A on inputs 0 and 1. A's dummy TX pin 0 stays disconnected.
There is no fourth chip, private vote latch or separate strobe wire.

Each local slot starts at 338+4j after START. O sinks D for three
ticks on a supply. O and N separately mask the first and last ticks
on Y. A simultaneous high can only be a need without a supplier
at the center, or the end of input. A starts three ticks after
its two senders. This avoids the initial false high. A's first
matching raw time h is at most E−3 on an omission and exactly E
otherwise, where E=338+4k in local coordinates. The latter match
is deliberately allowed to happen.

### Use TX credit as a second clock

A's second instruction is a guarded duplex cell with low duration
**119**. Give it one bit at T = max(340,E−117). It reserves
at max(h+4,T). Its first eligible raw time is

\[
 U=\max(h+4,T)+118, \qquad S=E+122.
\]

N sinks Y once at the verdict strobe S. A sinks D from U+2
while it waits. For an omission U ≤ S−3 and for a safe party
U = S. At every possible relative sampling time S−1, S or S+1
exactly those parties with an omission are pulling D low.
A safe reader thereby samples the group answer *before its own
late drive can change it*. O masks earlier reports by sinking
from E+2 to S−2 inclusive. This delay also leaves enough time for
the host to get the answer with its very next request.

[Duplex](../../Pinwheel/Collective/Duplex.lean) derives the
trigger and reservation timing. [VotePrograms](../../Pinwheel/Collective/VotePrograms.lean)
checks the compiled words. [VoteWire](../../Pinwheel/Collective/VoteWire.lean)
derives the centers and local matches. [VoteVerdict](../../Pinwheel/Collective/VoteVerdict.lean)
proves the verdict in every RX queue, one common Boolean result
and completion. Assumptions include a nonempty bitmap, the engine
histories, timely accepted bits at the senders, the stated
initial voter state, blocking until T, local Y, no premature
restart and the D tap bounds. Each remote D observation may
vary by ±1 tick independently between sources and samples.
This is a relative digital time model.

With exact alignment, `Launch.transcript` identifies D from
clock 95 through S+3. In this interval the supply union and the
verdict determine D. The time of each private omission is masked.
Extra path skew can expose information in the edges. The theorem
does not hide the supply union, individual pins, host traffic
or physical side channels.

### Host costs and controls

From reset, 981 clocks install the programs concurrently. Per
party there are 21+2⌈k/64⌉ host packets including installation.
Two TX bitmaps and one dummy bit go in and one RX bit comes out.
The sender refills are independent of the data. After A's START,
issue its offer at T−92 followed by a read, acknowledgment and
release. The elapsed cost through all releases, including boot, is

\[
 \max(2218,2099+4k)+\text{launch spread}.
\]

At 31 parties the aligned cold cost beats the
[serial lower bound](collective-compatibility.md#a-serial-construction-within-56-bits)
5k+1 exactly for k≥2,099 in range. In `vote-source-02`, one clock
of spread at k=4,096 takes **18,484 clocks** and 4,619 packets
across 93 ports. There are 279 installed words and 1,719,012 chip
edges per case. Change just the last party's last private need.
Comparing the 4,247 runtime replies, exactly the 31 verdict replies
differed. Every RX bit switched. The lower bound is 20,481, and
the constructive prefix strategy takes 20,537 serial bits.
This counts every host clock in parallel. It uses many more
endpoints and aggregate host bits than the serial conversation.

In [the pin tests](../../scripts/collective/vote_pins.py)
`vote-source-01` has 22 ordinary cases plus four controls. An
early START can produce a false veto. Delaying the strobe or
credit one tick in the short-pulse controls splits the vote. With
low duration 121 and a one-tick earlier post, the read succeeds
while busy with no bit. Both the following acknowledgment and
release are refused with the answer retained. A second read,
acknowledgment and release recovers it for 741 extra clocks.
This is why shortening the polling schedule by assuming that
a successful command contains data is unsafe.

```sh
lake --no-cache build Pinwheel.Collective.VoteVerdict
python3.12 -B -m unittest test.test_collective_vote
```

The proof checks service bounds. The full public transactions
and the static path patterns are separate examples. The large
pin suite `vote_large` replays the rejecting case.
