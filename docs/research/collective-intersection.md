# Can one instruction count the size of an intersection?

## Experiment

Keep the [open-drain convention](collective-protocols.md) but drop all
role distinctions. Let every owner use a single device with exactly
the same two instructions. Each holds a private bitmap. Ask for the
number of positions present **in all** the bitmaps. Allow the host to
time its own BUSY falling edge and charge the cost of timing. All other
participants and hosts should be unnecessary for decoding that number.
Check whether the same code can also count a union by local complementation.

Take `cc6162f4` as baseline. On one common D wire, connect TX from pin 0
and a sink on pin 1 enabled only during the high phase. Release both at
each boundary. Try a guarded stream with the shortest possible durations,
one cohort of synchronous starts and no missing reservations. Look at the
clocks of the comparator relative to the current raw bit. Can the high
drive itself supply an automatic acknowledgment after one extra clock?
Predict five clocks when anyone has a zero, six if everyone has a one.
Check whether an early host or a one-clock path delay silently changes
the computed operation. Use a halt as the second instruction.

Try one chunk, the longest fixed open-loop schedule justified for **all**
inputs, then longer streams. A variable bit time makes fixed deadlines
harder. Account explicitly for any observation used to choose the next
request. A schedule that consults the reference answer in advance would
invalidate the comparison. Compare the result with serial communication
and with broadcasting every row to a collector. Can we charge every raw
time and still win? Aim for a protocol with no device serving exclusively
as an observer or clock source.

## If this works

The total number of extra clocks is a sum of products of *local* bits.
With arbitrary local encoders, investigate exactly what this buys and
what it costs. Compare a literal integer readout with reading parity.
Try to identify the minimum possible number of positions as a property
of the function, independently of which local encoders are allowed.
Seek an example where a mathematical discovery becomes a better
protocol on these same two instructions.

A first test is a tripartite graph distributed across three devices.
Each party holds one of the three sets of edges. Can everyone learn
the number of triangles? If all we need is odd or even, does the
algebra of fast matrix multiplication lead to a strict savings even
for a very small graph? Test necessity for **arbitrary local encoders**
on the small case. Count local coding, wall clocks, host exchanges
and all sampled pins. Make the distinction between an improvement on
a given interaction and an improvement over every distributed protocol.

Use the [existing local allocation](collective-protocols.md#initial-allocation)
and [runner](collective-protocols.md#replay). Work from small source
checks and formal calculations up through a large case with refills.
Budget 2.5 million additional RTL chip edges and a shorter functional
gate check when the simulator is free. Keep every comparison and
control on the unchanged candidate. Preserve negative outcomes and
stop on unexplained divergence or resource pressure.

## Can the same wire agree on when to start?

The [duration proof](../../Pinwheel/Collective/CountWire.lean)
uses a common first reservation. Try changing just the idle mask,
leaving the two installed words alone. Start at arbitrary times after
installation. A blocked boundary releases both pins. Can every host
use the first rise on D to schedule its own *first* delivery and start
its local timer? Test a skew longer than a whole data interval, a late
first supplier, a missing supplier and repeated reuse. Check if the
latest arrival and the cardinality compose by addition in the observed
time. Use the same edge budget. Charge any external timing and waiting
and distinguish a slow participant from a physically disconnected one.

## One stream and a halt suffice

Connect outputs 0 and 1 on every chip to a single pulled-up D.
Read D on input 0. Install the same two words on every port,
`0x4004080420000001` and `2`. Use the default idle release.
Each owner makes its own TX offers. The only calculation required
to read the result is a subtraction on its local timer.

Let b be the pre-edge reservation time of a position. The boundary
releases both outputs. At b+1 every owner with a zero sinks D on
output 0. At b+2 output 1 of **every** owner sinks D regardless of
the data. These are the first two opportunities for a raw low after
the common high. The guard tests for low with the ordinary sampler.
If t is the first raw low the next reservation is t+4. The last cell
halts with the post-edge BUSY fall at that same offset. Thus D has
one of two shapes, 10000 and 110000. The width of the high records
the product of all r bits. In a transaction of k positions,

\[
 F=337+5k+\sum_{j=0}^{k-1}\prod_{i=1}^r x_{ij}.
\]

For a union complement the local bits and subtract the result from k.
The wire reveals the full intersection to anyone recording it. The
timer extracts the size with no RX traffic. No privacy is assumed.

[CountCell](../../Pinwheel/Collective/CountCell.lean) proves the
word encoding and step timing. [CountWire](../../Pinwheel/Collective/CountWire.lean)
proves `Launch.complete` and `cardinality` for arbitrary legal lengths
and numbers of owners from fetch, an initially blocked boundary,
accepted prefixes at the required times, a wired low on any sink,
and the runtime and ledger conditions. This includes staying busy
until F. A missing bit can delay *just one* reservation. There is
no general recovery guarantee.

With d additional low clocks, 1 ≤ d ≤ 255, use 4+d clocks on a
zero product and 6+d on a one. Each receiver may observe each
source independently between zero and d−1 ticks late at each tick,
provided it has at least one current source at that tick. An immediate
local path suffices. The test for a zero now lands inside a longer
low phase, and the immediate sink fixes the acknowledgment time.
At d=0 the theorem uses zero delay. [Training.synchronized](../../Pinwheel/Collective/Barrier.lean)
gives another option. Start with an extra all-one position to
coalesce first reservations up to two clocks apart. Remove its
known contribution and time relative to the earliest reservation.

### A causal refill schedule

The raw data rate is slower than a parallel quad host at each port.
The uncertainty about speed still matters. For a script independent
of the run, try to fill one or two 32-bit entries in each frame.
Check admission at +90 on the slowest input and first credit at
+92 on the fastest, with a 248-clock minimum start spacing. The
[fixed-script bound](../../Pinwheel/Collective/CountBudget.lean)
is sharp at **288 bits** in this model. Use frame starts
245, 493, 741, 1016, 1264, 1512 and offers of 64, 64, 32, 64, 32,
32 bits. The bound assumes no rejections, retries, delayed
reservations or input-dependent frame times.

For a longer bitmap each host watches the rises on D locally. Take
R(0) = 337 and let R(j) be the next boundary after j bits. Start
the first 64-bit request at 245. For each following block j ≥ 1
use the first legal start

\[
 B_j=\max(493, R(64j-42)+1).
\]

A six-bit counter initialized to 42 after the initial high suffices
to trigger on every wrap. This starts the next request *before* its
second free entry exists. Ten more bits to the required pop take
at most 60 clocks. At admission there are at least 31 clocks to
spare. Successive requests are at least 248 apart. Both credits
arrive in time. The earlier trial triggered at 32 instead. That
unnecessarily prolonged some last frames. Allow for packet spacing
even when only one extra bit is sent, as at k=65.

`CountBudget.lean` checks the inequalities, identifies each rise
on the resulting waveform and proves sufficient credit from the
posted prefixes. The [pin runner](../../scripts/collective/count_pins.py)
prepares a candidate transcript and recomputes the entire schedule
from each owner's own observed D. This checks causality for the
examples. A finite verified host controller implementing the policy
is still a separate obligation.

### Costs including all ports

Each participant has a host, two output sinks, one input and a timer.
From reset, installation takes 736 clocks. Start RELEASE at
max(245+248⌈k/64⌉, 338+6k) after START. Add 245 for that final frame.
This uses r(5+⌈k/64⌉) host packets on r parallel ports in the
rise-triggered version. Reusing the image saves three packets per
port. Sending every bitmap to a collector takes rk bits before a
reply. That is a weak comparison.

Even granting arbitrary interaction, a deterministic blackboard
with one public speaker per bit requires **more than k log₂ r
bits** for the zero test alone when all owners must learn the
answer. For each position choose the one party that omits it.
Two distinct such inputs cannot have the same transcript. Replace
the omitter's row at a differing position with its row in the
other input. That position becomes unanimous, yet the replaced
party could still see the same transcript with its new row.
One rejecting code is also needed. [Duration.lower](../../Pinwheel/Collective/Duration.lean)
even allows w simultaneous sinks in each logical round. Refining
a low by its first sink gives \((w+1)^d>r^k\) for d rounds. The
identity refinement is used only in the proof.

For r=128 the lower bound is 7k+1. The complete cold schedule
is shorter at every k ≥ 1,319 within the device count.
In `count-source-03`, 128 owners supplied 2,048 bits apiece.
All 128 BUSY outputs fell at 11,308, reporting **731**. The 4,736
packets finished in 13,607 clocks, against at least 14,337 serial
bits even allowing a bit every clock and free local work. The
[pin experiment](../../scripts/collective/count_pins.py) used
1,741,696 chip edges. There is no saving over an ideal simultaneous
AND followed by a local counter, or a claim about total work,
pin count, energy, load or maximum electrical fanout.

Controls on four bits include a one-clock start spread with an
unprotected first position. Both owners then agree on 4 instead
of 3. With three clocks of offset two stops disagree. With every
source one clock old, even four unanimous positions give a time
outside the code. Increasing d to 2 tolerates one tick, while
moving one path to two ticks gives distinct stops of 368 and 367.

## A barrier that also computes

Use exactly those words. Change only the committed idle mask to sink
output 0. Establish it once with a zero-length START and RELEASE
(490 clocks). Merely installing the image leaves D released.
A participant starting at aᵢ releases its idle sink at aᵢ+92 and
stays blocked on missing TX credit. For M = max aᵢ, D first rises
at M+92. Each host waits 153 clocks from that observation to issue
its first TX request. The first reservation occurs at M+337.

[Barrier.first and Barrier.complete](../../Pinwheel/Collective/Barrier.lean)
derive the maximum and the common stop M+337+5k+count assuming
armed idles, fetch, waiting and the regular feed and wire conditions.
Measure from the rise to read the cardinality without knowing M or
a common epoch. With a common epoch and arrivals spaced k+1 clocks
apart, quotient and remainder recover the maximum level and count
from the **same** finish time. This charges the waiting time for
encoding the level. The new operation composes maximum, addition
and product using the idle, boundary and active portions of one
execution.

The [source replay](../../scripts/collective/barrier_pins.py)
`barrier-source-01` runs three consecutive transactions. At k=257,
offsets 0, 1,806 and 774 give stop 3,565, level 7 and count 137.
A participant that never starts holds the primed group for all
800 observed clocks. Without priming the first party instead sees
a false ready. A disconnected peer need not hold the wire. A single
late TX post can silently return four instead of three.

```sh
lake --no-cache build Pinwheel.Collective.Barrier
python3.12 -B -m unittest test.test_collective_counting
```

See the [simultaneous runner](collective-protocols.md#simultaneous-pin-experiments)
for `counts`, `count_controls`, `count_large`, `barriers` and
`barrier_controls`. The [matrix study](collective-triangles.md)
uses local encodings to change what the same duration means.
