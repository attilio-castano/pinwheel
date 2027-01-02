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

## Compiler and two-clock results

[Ring.compile](../../scripts/collective/ring.py) returns a list of
commands by assigning destinations in reverse order. The compiler
executes the result from **every** input before returning it.
`send` enforces the wire limit separately. The two owners can call
`send` with their own shift directions. Non-shift commands in this
test are public. The [tests](../../test/test_collective_ring.py)
exercise all 256 four-state functions, larger examples, and each
of the six commands from all 1,120 represented states across
all 32 legal parameter choices.

[Bank](../../Pinwheel/Collective/Bank.lean) now permits different
edge schedules. `Connected.unique` still holds since unclocked
devices hold state. The [replay](../../scripts/collective/bank.py)
uses divisors p with active ticks p−1, 2p−1 and so on. At tick t
the driver has already taken floor(t/p) edges. Reconstruct each
input from those pre-edge drives and independently compare to the
input given that port. In `clocks-source-01` the two approval
examples had identical stimulus and trace digests before and after
this extension. The file hashes of the runner and proof changed.

[The pin script](../../scripts/collective/ring_pins.py) uses the
same conservative guard budgets as the five-state machine, one more
than the ceiling of four times the TX length divided by the stride.
To bound the drain, count matches during each frame from every
represented phase. For k = m+1, C uses 6k−1 to 6k+1 matches and E
uses 5 to 7. The header uses k and 2. These bounds are checked
computationally for all 32 m. Subtract the respective minima from
the budgets before scheduling RELEASE. After the stream X stays
low. E can block C at most two ticks in succession. A C hit within
eight clocks releases U four clocks later. This bounds the next
E hit by its stride plus twelve. Both schedules are independent
of the two owners' choices.

The simultaneous Lean source replay `ring-source-01` at
`ee7515a4` reproduces both `ring-pilot-01` trace digests. The
four-state pilot compiles (2,0,3,0) to 17 commands and uses 481
symbols. The other uses seven commands at E high = 256. For the
full tour take an Euler circuit on the five permutations. Insert
one merge from every state, recovering the old state by a shift
or exchange if necessary. New launches first steer to the paused
state. This covers all **396** state/command pairs in 468 frames.

| Launch | Frames | TX bits per owner | Matches before drain C, E | BUSY fall C, E in slow clocks | Fast clocks incl. release |
| --- | ---: | ---: | --- | --- | ---: |
| 0 | 163 | 65,267 | 32,350, 981 | 328,245, 268,672 | 704,878 |
| 1 | 163 | 65,267 | 32,368, 981 | 328,133, 268,524 | 704,878 |
| 2 | 142 | 56,867 | 28,215, 856 | 285,848, 234,111 | 614,270 |

The clocks start after separate installations. Each launch has a
fresh upload of 736 clocks per fast port and 981 per slow port.
The three traces contain 6,082,380 chip edges including installation.
Both host RX streams, every crossed guard input and all four
completion times agree with independent predictions. This is
command coverage, not an exhaustive test of all functions on 66
states. [Match counts](collective-weights.md) may carry additional
information about the path through those states.

```sh
python3.12 -B -m unittest test.test_collective_bank test.test_collective_ring
```

### Checking the full tour on the functional gates

The 6,082,380-edge tour has a matching RTL result in
[`large-01`](journal.md#large-networks-on-rtl-december-30).
At `0a021c23` there is time to exercise all 396 state and
command pairs on the frozen guard-03 gates too. Keep the
7.5-million chip-edge allowance per model. Avoid charging the
same RTL tour a second time. Use a fresh attempt, recompute the
simultaneous source and the expected signals, and match the gate
results to the earlier RTL receipts.

Extend the runner with an explicit option for an earlier local
RTL attempt and its **entire** results digest. Recompute that
digest from the suite files and require the bridge, tools and
RTL identities to match. Require a clean original run, check
again at completion, and record the reference separately from
any models run now. Test rejected references in isolation.
Try the two short `ring` cases from `all-01` first. Require the
following hashes for the selected complete results.

| Prior run | Subset | Chip edges | Selected SHA-256 |
| --- | --- | ---: | --- |
| `all-01` | `ring` | 128,620 | `4943890558cdffa02ca5a51d35f74fc9bf841160207a981cc815eba4b34ba6e7` |
| `large-01` | `ring_large` | 6,082,380 | `5a7c39fef7cfe65093189c16fb9528ac30388beb20a8ece1ec4dd63722a102c3` |

Keep up to four simulators in a single job. On a mismatch
or resource pressure stop that attempt and retain all files.
This comparison has zero gate delays and no pad model.

Both comparisons at `624fd9e9` passed. The gate result JSON was
byte-identical to the previous RTL result for each suite. See
[the journal](journal.md#feedback-tour-on-the-frozen-gates-december-30).
This brings every state-command pair in the 66-state tour through
both functional models. The tour does not enumerate all words.
To repeat with the preserved RTL receipt and frozen inputs use

```sh
python3.12 -B scripts/check-collective.py --tag "$NEW_TAG" \
    --suite ring_large --netlist "$GUARD_NETLIST" --models "$IHP_MODELS" \
    --against-rtl large-01 f9a416fecc906cf07bccaca409d0701f7b688c7169437db1e683852b15fff04d
```

Without that local receipt omit `--against-rtl` and its two
arguments to run both models on the selected suite.
