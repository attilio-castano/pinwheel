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
