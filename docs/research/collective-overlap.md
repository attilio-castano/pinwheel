# A joint histogram from two release windows

The [phase calculation](collective-phase-accounting.md) suggests
a useful target. Recover which of two pools can meet, for every
slot in a calendar, **in aggregate**. The output is four counts,
in order both, B alone, A alone, neither. The total number g of
slots is public. A pool can meet if every member of that pool
says yes. A veto from even one member is enough. There can be
many members on either side. A source belongs to one pool.

## Comparison and predictions before testing

Keep the same [public interface](../protocols/streaming-ready.md).
Change the wiring and the programs. Give up preservation of a
previous five-way register. Use two open-drain lines and a
Pinwheel TX for each calendar. Spend **one bit per slot per
calendar**. No RX or query-dependent decisions by a host.
Require that an external observer who knows no calendar can
decode the four counts from two BUSY falls. Charge the two
lines, two observers, two completion connections, individual
ports, local computation, launch, stop time, nonuniform clocks
and any skew correction. Compare with

* sampling both wires with an ordinary host and adding locally,
* the [one-wire codes](collective-histogram.md) which can
  preserve the register,
* separate counts, a one-wire pair of frequency counters, and
  transmitting calendars to a collector,
* the information bound for **any** two terminal timestamps
  on a fixed grid, with no other information about the inputs.

Do not presume an elapsed-time improvement over just reading
the two bits. The question is how little other work is needed
to turn the inputs into a count, whether we can attain the
right dependence on g, what fits in one actual transfer, and
how much synchronization the construction costs.

### Trial program

Take an integer m ≥ 3. Two ordinary guards C,E wait repeatedly
for A alone or B alone respectively. They resume testing every
p clocks following each successful raw test. Give the transmitters
a common period P = pm. Number the clocks of a cell 0 to P−1.
On an affirmative slot release A on [0,P−1−r) and B on
[l,P−1). Each negative input sinks throughout. Use the TX
output tied to an additional sink asserted during the unwanted
part of each cell. Both lines sink at the parked boundary.

Try p=4, l=3, r=2 first with synchronous launches. For the
second run try p=5, l=4, r=2 with each source's first TX
packet and subsequent offers delayed by either zero or one
tick, independently, after simultaneous START. Keep the
delays fixed per source. Both use one clock domain. Check
that every cell works after every predecessor, including
different last cells and the change into the readout.

| Accepted pools | C matches | E matches |
|---|---:|---:|
| Both | 1 | 1 |
| B alone | 0 | m−1 |
| A alone | m | 0 |
| Neither | 0 | 0 |

Write the counts as (h,b,a,z). Then C = ma + h and
E = (m−1)b + h. In particular the joint count h is
known modulo both m and m−1. Look for an exact decoder
and for collisions at g = m(m−1). Try to improve this
threshold allowing all four nonnegative pairs with
the **same** channel maxima. Compare with additional
passes when the input population is too large.

### Returning both counters without another data word

Use budgets L = mg+1 and R = (m−1)g+1. Each observer has
a single stream and a halt. At halt its idle pin goes low.
One B transmitter doubles as the reader. In two drive-waits
after its stream it first holds B low until C stops, then
holds A low until E stops. All other transmitters release at
halt. Choosing a B member for this job should keep B low
without a gap at the handoff even if that member arrives
a clock late. Try the opposite assignment as a control.

With LOW=1 on the observers use HIGH=p−3. Tentatively expect
a match at raw time t to finish a last cell on post-edge
t+p, counting both sampler clocks and fetch. Let T denote
the nominal raw boundary immediately after g complete cells,
338+Pg relative to START. Test the predictions

    c = T + latest A delay + p(L − C)
    e = c + 5 + p(R − E).

Round down the first difference to absorb one tick of skew.
Also predict the response to added feedback delay. Include
a negative timing control with an incorrect decoded result
despite successful commands. At a minimum enforce that no
counter runs out before T.

### Resources

Use [the same local limits](collective-protocols.md#initial-allocation).
One local search at a time. Reserve 20 minutes of single-thread
host search, at most 1,950,000 live records and 100 million
raw symbol clocks for these designs. Check the algebra and
the repeated-guard recurrence separately in Lean. Test exact
charges, the alias and timing limits on a separate host
model. For source-only public pilots allocate at most 25
million chip edges including a large calendar if practical.
Use fresh attempt names in `build/collective/`. Log any
discrepancy before revising a test. Record the exact selection,
bound and any additional costs before RTL or gate runs.
No board or fabrication claim.
