# One wire at two time scales

The [one-line histogram](collective-one-wire.md) raises
a question about the proposed skew control. Is a small
change to an offer time guaranteed to leave all logical
charges alone? If so, can the surviving uncertainty in
the exact time **do work**?

## Prediction before testing

A logical symbol lasts p ticks. If inactive, no tick
matches. If active, allow any support from a fixed family
of subsets of [0,p). A guard of stride pd tests this
predicate. Compare with a guard of stride d on the
logical symbols. Seek the following exact characterization.

* If all allowed active supports contain tick j, logical
  hit counts agree at every block boundary. If q is the
  number of logical symbols until the next eligible sample,
  the raw phase is pq+r with 0 ≤ r ≤ j. A skipped block
  keeps r. A quiet eligible block resets r to zero. An
  eligible active block sends r to the first member of
  its support ≥ r. Prove this for arbitrary streams and
  arbitrary d ≥ 1. Account for the final fractional phase.
* Conversely, if a common tick is absent and choices are
  independent, try forcing a miss in at most p consecutive
  active blocks at d=1. At larger d use padding between
  tests. If an earlier match would make a later one
  impossible there may be a stricter condition.
* On one four-clock TX, delay each transmitter by zero
  or one. The two pulse shapes share tick one. Hence
  expect no silent failure under this perturbation and
  correct results even when one or both falls move by
  a tick, by flooring both time differences. Allow
  asymmetric support changes at individual symbols.
  Keep the on-grid decoder as a control. Try an actual
  error one clock farther out.

The residue maps look like closure operators on a chain.
Composition can generate more than closure operators.
Compare with the [earlier programmable profiles](collective-catalan.md).
Try proving a compilation law including the logical
bill, residual program, valid input range and output
deadline. Find which products of closure operators
are actually useful on a shared predicate.

## Ordered bookings on the same wire

Take k tasks with dates strictly increasing in task order.
All participants must allow each selected pair. At each task j
number the possible dates j through j+F−1, using zero-based
indices. This exactly trims an unrestricted k by (F+k−1)
problem when asking if **all** k tasks fit. Ask two questions.

1. How far through the list of tasks can we get subject
   to the trimmed date windows? A prefix can leave room for
   later tasks even if no completion exists.
2. How many of the kF candidate pairs are vetoed?

A direct private ballot is a k by F rectangle. Transmit
it by diagonals of actual dates. At frame i list the
vetoes at (j,i+j), from j=0 to k−1, then one mandatory
sink. Each bit takes four clocks. Any veto makes the
wire low. The usual stride-four observer should count
all vetoed pairs plus F. Put a second observer on the
same net, with stride 4(k+1). Expect one match per
frame. If the previously reached phase was r, the next
phase should represent

    min({j ≥ r with (j,i+j) vetoed} ∪ {k}).

Prove that this is optimal, even when it advances many
tasks at once. A nondecreasing choice of frame indices
corresponds to strictly increasing dates. Try ending
the slower stream on the last such match. Read both
answers from two BUSY falls. Look for a pair of inputs
separated by one clocked symbol at the very end but by
many tasks in the result, with identical veto counts
and identical marginal opportunities. Keep one-tick
offer skew. Price the crest of the FIFO demand.

### Removing the mandatory hit

Try using **exactly kF bits**. Change the slow stride
to 4k, keeping the number of credits at F. A frame with
no eligible veto may report complete success by omission.
If no such frame occurs, predict a precise phase at
the last fall. If one does occur, expect at most F−1
data hits, hence a fall on or after the next period.
Charge the longer worst-case drain. Decide whether
this also works with distorted pulses. Investigate a
communication lower bound for fixed independent uploads,
and the costs of an adaptive or serial solution. In
particular adaptive queries can walk a boundary and
skip many entries. Compare the costs of the count and
the scheduling query separately. Include a comparison
with sending the inputs to a controller and returning
a decision. No claim about general sequence alignment.

### Scope

Keep [the local limits](collective-protocols.md#initial-allocation).
For this line allow up to 20 minutes of single-thread
search and 100 million raw guard ticks in the host
experiments. Enumerate small programs against independent
subsequence or scheduling oracles. Probe one large instance
using ordinary encodable strides up to 256 before
considering other rhythms. Allow 8 million chip edges
on the source engine after recording specific controls.
Record the outcome and budget before any RTL or gate
checks. Keep proofs, simulations and physical hypotheses
separate. No new clocks, ports or instructions on the chip.
