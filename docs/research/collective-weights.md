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

## The cost of retaining alternatives

The unrestricted five phases break the apparent relation between
the two totals on the framed commands. A pair of equal-length
identity words in `weight-pilot-02` suggested that even one state
could be charged independently of all the others. But few short
words can add a match to every possible subset of input states on
both channels. Is this scarcity intrinsic?

Use the same guard pair as at `702ea3e5`. First try short words
using the exact graph and verify every selected word on raw ticks.
Seek a construction which can charge a whole vector in a fixed
number of symbols, including when another party decides whether
to apply the transition. Preserve length, mask, input phases,
counter ranges and timing assumptions. Compare a finite compiler
with programming one state or one weight at a time.

For a lower bound, follow all possible states at once. Two states
cannot become distinct again once they coincide. A program ending
in a permutation must therefore travel through sets of distinct
states. Compute the exact region of long-run average match counts
using cycles and integer potentials on these sets. Compare one
known path with maintaining all five alternatives. Check which
boundaries are attainable and whether they leave room to compute.
A limitation only on a particular family of opcodes is weaker than
a restriction on every raw program.

Keep the [shared local limits](collective-protocols.md#initial-allocation).
Use single-process graph checks, up to two million live weighted
states, split larger joins by intermediate states and stop on
unexpected behavior or memory pressure. Use small exact certificates
in Lean where possible. No additional simulation allocation for
the mathematical search.
