# Can the host go quiet during the whole repair?

## The comparison

Start at `da8deccd`. Keep the [editable
program](collective-return.md#editing-a-program-without-losing-the-theorem)
and its independent greedy meaning. The 63-chip
implementation lets each participant load
new bits during the run. Fix the conflict graphs
as on the page and give each of the 12 requesters
only one private START operand. The three seven-bit
columns of the roster and the four-bit question
can be installed independently **before** launch.
No installer sees an intermediate address.
Compare changes of input, program and host service
honestly, including cold boot from scratch,
whether changes require reloading, total port
clocks, number of clocks, actual connected nets
and latency. Keep the general Flow installation
as a control. Same unmodified silicon in all
experiments.

Use the existing [short comparison limits](collective-showcase.md#short-path-to-test),
one workload at a time and one concurrent proof
thread. Use fresh `quiet-*` names for the local
evidence. Allow up to 1 million chip edges per
pilot. Before a longer independent replay record
the cases, time and resource limits here. Check
the two edits, the answer-preserving roster edit,
full coverage, a changed question and deliberate
timing faults. Check the request space separately
from individual wire and timing obligations.
No global optimality claim or physical testing.

## A candidate layout

1. Allow a successful grant only at a particular
   time. A second START credit delays a request
   past its slot. A conflict delays the first
   credit. Either way the transmitter can still
   complete normally. Can all late votes be kept
   out of every future aperture? B inhibits the
   next job on a private bus. A needs only jobs
   2 and 4 to inhibit another one. Copy 2 a slot
   later with an extra pulse row. Merge all 12
   grants on a single pulled-up wire.
2. Have a single guard wait for the grant line
   to be free at a short strobe. Change the
   **first** such reply into a pulse that selects
   one time in each of three independently stored
   columns. Include an all-served sentinel.
3. Match a column bit with the pulse. Delay
   each response in proportion to crew number.
   The fastest response should win, including
   an unconditional fourth, fallback response.
   Can a late common pulse complete **all**
   the losing chips without affecting the answer?
4. Give the RX chip only this race wire and
   a periodic table. Use the first low to sample
   the other input. If jobs are 36 clocks apart
   and crews nine clocks apart then the same
   four-bit question works in every job. Try
   every question with one periodic stream,
   including 0101, 1010 and a run across the end.

Aim for continuous independent zero-to-two
clock tap delays. The seven dates and eight-bit
guard limits make the far boundary interesting.
Keep synchronous launch, pre-edge snapshots and
stable open-drain resolution explicit. Require
a real queued RX bit, all devices released and
no unexpected timeout. Preserve failed attempts
and examine whether the interface assumptions
change when any component is reused.

## Pilot and a simpler candidate

`quiet-pilot-01` passed a relative path twice
to the Verilog compiler. Keep its compile log.
With an absolute output path, `quiet-pilot-02`
ran five connected RTL trials using delay two
everywhere. All 22 chips accepted their commands
and released. For the usual two edits the queued
bits were 1 and 0. The raw samples were at 389
and 470. The sentinel, the all-yes question and
the all-no question returned 1, 1, 0. This is
a pilot. Keep its Verilog, pin files and log
until the comparisons have been independently
replayed.

That program used one credit for a request and
two for no request. A second credit means a
second guard, with a possible further conflict.
The bit counts 1 and 2 also change two literal
bits. Try instead the actual **zero count**.
It skips the stream, leaving the rest of the
program intact. With six LOW clocks this should
place the unused pulse nine ticks early. A
granted request would be exactly on time,
a rejected one at least five clocks late.
Test whether getting rid of the second contact
simplifies the proof and changes exactly one
START bit. Keep both the vote pulse and the
delayed copy away from the other slots.
Same comparisons and limits.

### The zero-credit trial

`quiet-pilot-03` reproduced the five answers.
`quiet-pilot-04` reconstructed their pre-edge
inputs, drive enables, levels, BUSY and queued
RX results with [intervals computed from the
words](../../scripts/collective/quiet_pins.py).
Model a sink as a set of ticks. Compute provisional
drives assuming any later port is silent. Resolve
every input again with the **complete** drives
and require exact closure. All 4,032 question
positions and displacements matched in
`quiet-table-01`. One unguarded periodic
stream with one aperture per period suffices
for each of the sixteen cyclic patterns.

This trial has 94 uploaded words, six maximum,
3,073 ticks through RELEASE, 39,696 active
port ticks. Keep it. Can we save one word on
each of the three longest images by sending
a **veto** on no and releasing on yes? Then
HALT would automatically prepare the final
clean-up test. Check the last possible low
tick from the preceding row against the
earliest clean-up pulse. Try tightening the
closing deadline after checking the latest
output. Same bounded comparisons.
