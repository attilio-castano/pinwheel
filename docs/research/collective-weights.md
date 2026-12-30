# Can a feedback program report its past as well as its final state?

The [phase compiler](collective-scale.md) at `ee7515a4` exposes
two numbers in addition to the finite state. Each guard has used
some of its matches when the data ends. For instance one left shift
appears to spend an extra C match if and only if the current row is
left. Repeating the shift k times restores the state. Can we count
visits, decisions or transitions *while executing a program*, then
recover their sum from a public event without reading the path?

## Experiment

1. Determine when the two weights are independent. Look for a
   potential on the states, including intermediate states, whose
   difference accounts for a linear combination of the two counts
   and the program length. Check every framed command, then try
   general words with the same endpoints. Preserve short witnesses.
2. Try to synthesize a state update and a charge chosen separately
   for each incoming state. Start with the [five phases](collective-feedback.md).
   The roles may supply different operands. Check whether control
   of the charge can survive arbitrary concatenation, unchanged
   durations per command and masking by another owner.
3. Check whether one or both guard completion times really recover
   these charges. A match budget alone does not guarantee that one
   guard's release has no effect on the other. Include the full tail,
   startup, readout and cost of loading the program. Seek a specific
   useful automaton and compare a direct encoding.
4. Look for a general proof, and a counterexample to each proposed
   invariant beyond its hypotheses. Reuse the [local allocation](collective-protocols.md#initial-allocation).
   First investigate with raw recurrences, small graph traversals
   (up to a few million branches each) and Lean proofs. Limit first
   pin tests to 500,000 further RTL chip edges and a small gate
   sample subject to throughput. Stop on resource pressure or any
   unexplained discrepancy. Keep the layout, interface, scripts
   and clock contract fixed across comparisons. No physical claims.

## First application to try

Each contributor has a bitmap of usable times. Compute the total
number of jointly usable slots and the number of distinct contiguous
windows. This distinguishes a single run of ten from ten isolated
opportunities, even when no one knows where the other participants
are available. Let the state be the last joint bit. Seek short
nested words encoding zero and one, so that driving bitwise AND on
any number of streams presents the word for their joint bit. Require
each word to end in the phase for its bit from either incoming state.

If B(i,j) records the two match counts for that transition, start
and end at zero with a trailing zero symbol. For N common slots
in R runs, the charge above the all-zero schedule should be

\[
 N [B(1,1)-B(0,0)] + R [B(0,1)+B(1,0)-B(0,0)-B(1,1)].
\]

Check for linearly independent coefficients and then try to recover
the two totals from the two public completions alone. Compare the
same goal with exporting the bitmap and scanning it locally, with
two independent count programs, and with a serial conversation.
Look for shorter encodings, earlier failure and ambiguity at the
trailing zero. Keep the allocation above.
