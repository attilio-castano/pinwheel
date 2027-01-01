# The first broken promise

A requester has a private list of requirements.
By rank, test the level of the corresponding
unit in a set of offers. One requirement might
allow levels {1, 4}, another {2, 5, 8}. Each
has a private action bit on failure. What if
only the **first failure** is to decide? Can we
make the ports that pass the entire list eligible
for the next allocation, without sending any
result to a host and back?

The [direct valuation](collective-listeners.md#exactly-the-functions-of-a-direct-listener)
gives an obstruction. On two rows ask for one
exact pair, (1,3). Compare it with (2,2).
Neither the min (1,2) nor the max (2,3) is
that pair. Even the XOR identity fails. It
also fails for any sum of independent row
charges read as parity. Thresholding or looking
up the full sum is a different readout.

## Try changing a single drop bit

Use the [covered sort](collective-assignment.md).
A listener previously only dropped late, on a
selected high. In each comparison the cover is
guaranteed to offer A. Arm the early drop D of
a listener at a particular position. Predict:

* If an earlier selected high was heard, the
  listener is already late. It cannot take D.
  At retirement it comes back.
* Otherwise it enters the early phase. This
  never clears during the sort. It can still
  pay on a drive at that same position. A high
  right there should be too late to save it.
* With one high per level and a final ID bit,
  test any subset of the levels, and arm D at
  that ID bit. If wanted, pay once on a miss.
  This accepts arbitrary products of subsets
  across rows. Missing supply should fail.
  Try count, first failure, prefix length and
  an action bit at once on different ports.
* Preserve the count policy and every supplier
  and ordinary listener readout. Account for
  both clocks of the new port and the drain.
  Then try to consume the resulting live set
  directly on the wire.

## What to prove

For each listener a block should have an
independent summary. Starting live, did it
remain eligible for the next block? How many
relay hits and unused detector credits did it
earn? Entering permanently muted should pay
nothing on either account. Concatenation
should keep the first fees plus the second
fees gated by the first eligibility. Try to
prove the exact algebra for arbitrary per-bit
tests, early stops, offers and empty rows.
Prove the public cover condition and
composition at the contact level. Look for a
sharp upper limit as well as a construction.
What else can one listener do?

## Scope

Use the [same limits](collective-assignment.md#limits).
One Lean thread on the existing duplex semantics
during earlier replays. Use fresh `checkpoint-*`
attempts. For finite checks after those replays,
at most 1.8 million live states and 50 million
transitions or port-ticks per partition, 20
minutes CPU. Include empty, delayed, early,
simultaneous and late cases. Set a separate
digital budget after the first predictions.
Hold comparisons, provider roster, guard
images, public wiring, host clocks and row
positions fixed across paired programs.
Charge separately for an export or a change
of eligible speaker. No candidate or layout
changes.
