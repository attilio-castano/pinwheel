# Can feedback exchange two states?

[One guard](collective-cycle.md) cannot swap two phases and leave
a third fixed. What if each of two guards sees the other's output?
Keep each stream instruction and the wiring fixed for the run.
Require both owners to read the answer without changing any host
request in response to it.

## Test and decision

The exploratory search found two candidate rhythms. Two mutually
inhibiting guards at strides 6 and 8 appear to generate all maps
of five states by composition. Strides 6 and 11 with opposite
senses appear to need just 24 TX symbols to select any map.
Use the second pair for the next tests. The first in-memory search
accidentally tested self-feedback. Its negative result has no
bearing on the crossed circuit. Recheck the crossed design with
a separate event simulator and the public-pin tests.

The candidate uses an ideal shared data wire X and individual outputs
U and V. Each guard has an input for X and another for its neighbor.
One waits for X low and V low. The other waits for X low and U high.
Explore both a single selector and two selectors with simultaneous
readback. In the latter case use a 2:1 frequency ratio. Test whether
the AND of two independent TX words can select a function or leave
the state unchanged. Count the clocks, the two hosts, the launch
and end effects, and any extra symbols needed for readout.

Starting from `53efaa81`, require a reconstructible exact-length
search, independent forward prediction, a small state-changing test,
a timing control and a traversal of every input state for every
function. A response accepted by the transport with incorrect state
counts as a failure. For the largest traversal, budget about 15 million
chip edges. Expect tens of minutes for RTL and several hours for
full gate replay. First check smaller runs, then allocate the
remaining [local budget](collective-protocols.md#initial-allocation)
according to measured cost. Reuse the public-pin runner, frozen
input hashes and four-process limit. Stop on any unexplained
discrepancy or host pressure. Retain attempts under
`build/collective/`. No physical layout, board or first-invention
claim follows from the search.
