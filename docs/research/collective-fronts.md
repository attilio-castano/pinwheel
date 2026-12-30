# How much state does a distributed timetable need?

[The route compiler](collective-catalan.md#timetable-version)
widens h time labels to an odd width k ≥ h+B to permit delays
through B. Test whether a smaller guard can compute exactly the
same result by taking more time. Start at `fb22cf48` with the
one-guard alphabet and network contract unchanged. Keep the
same arrival labels, data distribution, simultaneous minimum,
one block per leg, public maximum delay, reception of the
winning time path and reference speed. A length n block must
take b+i to b+n−B+F(i) for **every** 0 ≤ i < h. Take 1 ≤ B < h.
Assume F is nondecreasing and i ≤ F(i) ≤ min(h−1,i+B).
Minimize n at a given width and input origin. Then vary k
and charge all the physical slots in a route. Compare the full
reference implementation as well as a sparse and a dense baseline.

## Hypothesis

Program the identity arrival function first. Each of its h
trajectories waits B times. They must stay distinct because
their final positions are distinct modulo k. For a different
profile F, leave denied just the first B+i−F(i) waits of
trajectory i. Everything else is open. If those requests can
be made independently, then anonymous wire resolution takes
the union of prefixes and computes the earliest arrival.
A tentative argument is that another trajectory could stop
a released one only if a later input offered an earlier time.
Test this over the seam as well.

With 0 < h < k, write g=k−h and let M count the waiting
positions per turn. Number the waits in order, starting at
zero for the first position at or after b. Try assigning the
l-th wait of trajectory i (both zero-based) to the position
with index

```text
i + floor(l/g) max(0,h−M).
```

The date of a wait at p is p−b−i+l. Compare its last date
plus one with the true minimum. The h=k and M=0 cases need
separate attention. Seek an impossibility theorem that allows
arbitrary open-loop sender codes with this timing reference.
Check the cost of changing that reference.

## Work and evidence limits

Use the [private functions](collective-catalan.md#evidence-plan)
budget for search and proof, in fresh attempts. Compare small
partitions against exhaustive play, including arbitrary available
phases. Check profiles, pairs and multi-leg composition with the
existing oracle. Compare scaling at larger widths before choosing
examples. Use the same guard-03 digital test procedure for a
fresh suite of at most two million edges per model, with one
job and at most four concurrent simulators, after source agreement.
This study changes no candidate hardware or physical assumptions.
