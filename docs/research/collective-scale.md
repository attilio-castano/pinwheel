# Scaling the feedback machine

## Question and test

Does [the five-state example](collective-feedback.md) depend on
small numbers? The family below grows with one high
duration, leaving the other fields and the three wires unchanged.
Compare it with the [single-guard bound](collective-cycle.md).
The proof gives generation **by composition**. Count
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

## Construction

Choose m ≥ 1, k = m + 1 and N = 2k + 1. Keep C at stride six.
Set E's high duration to 8m, its low duration to one, hence stride
8m+3. In this chip m can be at most 32. One TX symbol is either
0000 or 1110 as seen by the two guards. A run of N ones
puts the machine on the following orbit. The two delay stages have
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
followed by N−2 ones. A decrements only the left index modulo
k. J decrements both indices. A takes the spare to L(m) and
J takes it to R(m). These last two destinations are essential.

With words executed from left to right, write B for N−1 ones followed
by A. This exchanges L(j) with R(j) at every j. Six words of
equal length 5N−2 provide the interface.

| Word | Action |
| --- | --- |
| N ones, B, B | Identity |
| A, B, B | Rotate only L |
| B, A, B | Rotate only R |
| A without its last 1, A, A, B | Rotate both rows |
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
Reading their position identifies the state. At 66 states each
operation with observation then costs 400 TX bits per owner. The first
67 bits prime the circuit, leaving room for 163 such operations in one
transfer.

## A compiler with a worst-case bound

[Ring](../../Pinwheel/Collective/Ring.lean) and
[RingCuts](../../Pinwheel/Collective/RingCuts.lean) prove the orbit
and the actions of A and J for every positive m. The
[six compiled words](../../Pinwheel/Collective/RingPrograms.lean)
include four shift choices. Two senders can independently set
symbols 0 and N−1. Their resolved word executes both shifts, one on
each row. These choices are local. The wires can reveal them.

The [compiler proof](../../Pinwheel/Collective/RingUniversal.lean)
brings any pair on different rows to the two top positions in at
most m instructions, since both rows can turn at once. Undoing the
rotations costs at most another m. Exchange the two tops in one
instruction. Merge one onto the other in two, or three for the
reverse direction. A pair in the same row needs at most two more
exchanges across rows. This gives 6m+5 instructions per assignment.

[Transform.Closed.assign](../../Pinwheel/Collective/Transform.lean)
assigns the output of one more input while keeping every unassigned
input's image distinct from every other image. Merge if an earlier
assignment already has the requested destination. Otherwise exchange.
The bound follows even for constant functions, permutations and
functions that never stay within one row.

For D = (6m+5)(2m+2), there are two uniform upper bounds including
startup. These are guarantees, not minimum lengths.

| Observation | TX symbols per sender | Example |
| --- | --- | --- |
| Every instruction | N+(6N−2)D | 50,527 for any function of 14 states |
| Final state | 2N+(5N−2)D | 62,450 for any function of 16 states |

In the second example E's high duration is 56. For 66 states
the bound exceeds 65,535. The 163 instructions above apply to
specific programs that fit. Startup selects L(m). A transformation
works on **every** starting state, including when preceded by
another transformation in the same transfer. Budget that prefix
too. An additional arbitrary transfer does not preserve the phase.

## How many observations are needed?

The first U sample is high for L. At offset 2t+1, for t from 1 to m,
the sample is the comparison j < t for L and its complement for R.
One scan thus offers a choice of comparisons. For k=33 the host can
read the row and binary search the index in at most six further bit
lookups in its buffer. Both physical receivers still sample the full
stream in this design.

Any **fixed** choice of positions that distinguishes all the states
needs exactly k positions in the best case. R(j) and R(j+1) can
only be separated at 2j+3 or 2j+4. The pair R(m) and L(0)
requires a sample at 0 or 1. These m+1 requirements are disjoint.
[RingRead](../../Pinwheel/Collective/RingRead.lean) proves necessity,
sufficiency and the comparison formula.

[RingClock](../../Pinwheel/Collective/RingClock.lean) connects the
result to two histories of the actual sampled-ready engine. Its
`Realizes.seq` theorem composes the transformations by concatenation.
Four guard clocks per symbol are subtracted from the time available
under the hit budgets. No host reads a state to initiate the next
operation. `Realizes.launch` starts from the two armed drive-waits.
The common clock, wiring, exact source waveforms, lack of resets
and sufficient remaining counts are hypotheses. The source TX
service, delivery to both owners and final drain need separate checks.

```sh
lake --no-cache build Pinwheel.Collective.RingClock
```

## Checking the two clocks

Use `dc1e848f` for the proof baseline. Exercise the six commands
from all 66 states, including a different bit from each owner in
the shift commands. Check a tour in at most four launches and a
short pilot. Bound this allocation at 7.5 million chip edges per
model, reusing the existing RTL, digital clock ratio and pins.
Run the long gate sample only if time permits. First replay in the
Lean session model. Extend the simultaneous runner to let ports
take edges at the end of each group of two fast ticks. Resolve all
inputs against the states *before* the current edges. Check those
inputs again from the recorded pin outputs, with each idle port
holding its last outputs. Confirm a previous equal-clock reference
digest before relying on the extension.

A second question concerns the cost of compiling. Fixed frames keep
the interfaces simple but are wasteful. Can we replace the uniform
cost for a shift or exchange, or absorb it in the next operation?
Measure the resulting range before claiming a transfer can realize
every transformation. Start with small exhaustive comparisons and
specific counterexamples, within the same allocation.
