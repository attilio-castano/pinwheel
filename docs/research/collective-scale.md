# Scaling the feedback machine

## Question and test

Does [the five-state example](collective-feedback.md) depend on
small numbers? The candidate family below grows with one high
duration, leaving the other fields and the three wires unchanged.
Compare it with the [single-guard bound](collective-cycle.md).
The proposed conclusion is generation **by composition**. Count
the length of every word and the capacity left after readout.

Using `35c6abab` as a baseline, first verify the family against the
raw recurrence, then check a general construction and try large
instances with the [same runner](collective-protocols.md#replay).
For a physical-field example use 66 states. Include the largest
legal duration, transitions from every represented state, inspection
of both independent RX streams and an example with private choices.
Budget a few million additional RTL edges and a smaller gate sample
subject to measured throughput. Use the [same allocation](collective-protocols.md#initial-allocation)
and fresh attempts in `build/collective/`. Keep the full five-state
tour separate. Do not infer an improvement without checking input
coding, clock ratio, host service and terminal behavior.

## Candidate construction

Choose m ≥ 1, k = m + 1 and N = 2k + 1. Keep C at stride six.
Set E's high duration to 8m, its low duration to one, hence stride
8m+3. In this chip m can be at most 32. One TX symbol is either
0000 or 1110 as seen by the two guards. A run of N ones should
put the machine on the following orbit. The two delay stages have
equal values at the tabulated boundaries.

| State | Phase C | Phase E | U | V |
| --- | ---: | ---: | ---: | ---: |
| L(j), 0 ≤ j ≤ m | 1 | 8j + 2 | 1 | 0 |
| R(j), 0 ≤ j < m | 5 | 8j + 6 | 0 | 0 |
| R(m) | 5 | 0 | 0 | 0 |
| Spare | 0 | 0 | 0 | 0 |

One 1 takes R(j) to L(j), L(j+1) to R(j), L(0) to the spare and
the spare to R(m). Only the 2k labeled states carry data.

The key claim is about a single zero or two zeros at the start of a
period. Write A for a zero followed by N−1 ones, J for two zeros
followed by N−2 ones. A should decrement only the left index modulo
k. J should decrement both indices. A takes the spare to L(m) and
J takes it to R(m). These last two destinations are essential.

With words executed from left to right, write B for N−1 ones followed
by A. This should exchange L(j) with R(j) at every j. Five words of
equal length 5N−2 suffice if those claims hold.

| Word | Proposed action |
| --- | --- |
| N ones, B, B | Identity |
| A, B, B | Rotate only L |
| B, A, B | Rotate only R |
| 4N−2 ones, J | Swap L(m) and R(m) only |
| 4N−2 ones, A | Increment R except R(m), which moves to L(m) |

Following the last word by a rotation of R merges one pair and fixes
the other states. Independent rotations let us choose the endpoints
of a swap or merge. An exchange inside one row can use the opposite
row as an intermediary. Any finite function can be built by merging
each fiber to one representative, then permuting the representatives
to their destinations. This argument concerns arbitrary concatenations,
before imposing a 16-bit transaction count.

N further ones expose U over an entire turn and leave the state fixed.
There is exactly one adjacent pair of zeros around this circular word.
Reading their position should identify the state. At 66 states each
operation with observation then costs 400 TX bits per owner. The first
67 bits prime the circuit, leaving room for 163 such operations in one
transfer.
