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

### Carry only the delay that matters

For a known deadline, also give each leg a public lower
bound on time spent on a feasible connection. Remove the
cumulative lower bound from the logical time, keeping one
extra label for failure. A late prefix that cannot possibly
finish by the deadline can be reported as unreachable. Check
that all final answers, and all intermediate times and ties
of a successful path, are unchanged. Include impossible
routes and compare the reported time of failure. Hold all
timetables fixed for the eight-provider comparisons and
distinguish reducing the required output from using a better
compiler. Compare the complete public Pinwheel transactions,
including return records. Also count a simple host publication
of raw departures and a serial bit protocol. A public minimum
duration is additional information the original compiler
did not assume.

## Proposed pin comparison

Repeat the original eight-leg timetable and express cancellation
without new lower bounds, at k=17 (186 dates, 1,674 schedule
bits), then with lower bound one per leg at k=5 (29 dates,
87 schedule bits). Require the same arrivals at 8 and 9,
intermediate times and all local witnesses. Include a skewed
run, a prefix too late to finish despite an available service,
a panel of all compressed starting states and a longer chain
of 64 legs with eight alternating providers. The latter has
67 original labels and two feasible excess-delay values plus
failure. Use independent propagation of all reachable times
from raw departures as the oracle.

Also run five-level masked programs through a full panel.
Compare the previous two simultaneous private rules with a
recomputed placement at one and two slots of guaranteed
reserve. Use a maximal set of declared omissions and a
negative control where the omissions are applied to the
old table without recomputing it. A crossing obstruction
is tested at compilation. Keep these cases inside the
combined two million chip-edge limit.

## First comparisons

[Every enabled subset](../../scripts/collective/front_search.py)
was played on small wheels, keeping the vector of waits of all
identity trajectories. None can be merged, or exceed B, on a
successful schedule. A repeated frontier at the same clock
residue certifies impossibility. At widths 2 through 7, every
nonempty set of wait positions, every origin, every h=2,…,k
and every B=1,…,h−1 gave 26,318 cases and 7,960 impossible
ones. The predicted lengths or impossibilities all matched.
Through width 6, 79,366 profiles were replayed. Through width
5 the simultaneous code test covered 102,386 pairs.

### Eight providers

[The connected source comparisons](../../scripts/collective/front_pins.py)
passed. The raw services, arrival sequences and sets of
winning providers matched the previous runs, including after
cancellation. Each provider has one command port working
in parallel with the others. Clocks include boot through
release, using the original host scripts. Commands cover
all nine chips. One bit per provider per slot on X contributes
to a simultaneous decision. The separate G carries the reply.

| Method | k | Dates | Schedule bits per provider | With framing | Commands | Clocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| [Original](collective-catalan.md#first-results) | 21 | 164 | 1,804 | 1,816 | 517 | 16,513 |
| Identity trajectories | 17 | 186 | 1,674 | 1,684 | 485 | 15,533 |
| With public minima | 5 | 29 | 87 | 91 | 85 | 2,506 |

The first change preserves the whole profile interface. Increasing
the number of dates buys shorter dates. The second assumes a
public lower bound of one time unit on every leg. It carries
only lateness 0, lateness 1 or failure. A separate case had
a first service arriving at 3. The guard could already report
failure then, although the first service was possible. Even
the seven mandatory remaining units would only reach 10, the
unreachable label.

With the reduced interface a panel returned 8,9,10 at starts
0,1,2. A mixed-rate run returned 8. The canceled eight-leg
case stopped four clocks earlier than the express case on
the same runtime schedule, arriving one unit later. A 64-leg
case with an express canceled at leg 29 arrived at 65.
Eight providers transmitted 709 bits each, using 245 commands
across all nine devices and 7,945 clocks. All providers failed
on their own.

The guard still needs a complete stream and a separate return.
On these sparse fixtures one can enumerate the services directly.
The rapid change with a stronger public contract does not
establish a general communication advantage.
