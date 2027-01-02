# A whole transition table on n+4 sites?

At `37b1879d` with the
[common bank](collective-language.md#one-compiler-argument-for-both-banks)
of `a5b3712e`. Use the consolidation budget. No
changes to the candidate. Try a different point
on the width versus duration curve.

## Prediction

The [direct register](collective-language.md#the-price-of-being-able-to-change-the-program)
already achieves a good middle ground between
workspace and length. At the cheap end for sites,
the same counting bound says that using O(n)
sites requires Ω(2ⁿ) slots for the worst n-bit
transition. Can we attain this with just four
sites beyond the direct register **including**
the permanent speakers, with no additional
physical primitive or live host decisions?

Assign each bit the private binary table it
needs given one OR of the current bits.
Try these operations for two distinct words
a and b with pivot i where they differ.

1. Map a to all zeros, b to a singleton one
   at i. Subtract a by XOR. At other positions
   differing between the words, also XOR in the
   shifted pivot. This is invertible and looks
   like **one** broadcast of the original pivot.
2. Ask whether any position except the pivot
   is one. On silence, flip the pivot to swap
   the words. Alternatively set the pivot to
   one to map just a to b. Keep all other bits
   unchanged.
3. Undo the coordinate change in one broadcast.

A possible compiler for a finite function fixes
one new point at each recursion. For a moving x,
if some other point y has the same image, first
collapse x onto y. The residual function can
now fix x. Otherwise the target of x cannot be
fixed. Transpose x with its image on the output
side, solve the resulting smaller problem, then
transpose back. Try to prove that one end of
the program or the other always works with the
same bound of three instructions per point.

Each instruction has two scratch sites, two fixed
speakers and 15 slots in the standard OR layout.
Keep the schedules of the positive and negative
layouts distinct. Count W = n·2ⁿ private table
bits, coded program size, local setup work, site
count, slots and the fixed numerical limits on
words and credits. Do not assume serial rewrites
preserve independent table edits. Compare samples
and bounds with the earlier row/column scheme,
including sparse updates and structured functions.
Run exact small checks and cost models under the
existing [limits](collective-language.md#comparison-contract)
after the ongoing fleet experiment.

### A simpler elimination order

Instead of searching the entire table for duplicate
images, scan the remaining inputs in any fixed order.
Let x be next and y its current target. If y occurs
among the still unprocessed inputs, undo a transposition
on the **output**, even when the image is not unique.
This can never affect an already fixed point. Otherwise
y is fixed, so we have a collision witness immediately
and can prepend the collapse x to y. Skip x if it
is already fixed. Try this version for a deterministic
compiler and charge its offline work.

## Result

Yes. [InPlace.direct](../../Pinwheel/Collective/FlowProgramTable.lean)
programs every map on direct n-bit registers with
**n+4 sites, at most 45·2ⁿ slots**. The output
can feed another such program. All helpers are
ready again. Add a load and a final vote to get
the RX bit under the existing `Readout` assumptions.
The compiler never queries the register midway.

### The coordinate calculation

Pick any i where a and b differ. Write d for
a XOR b with the pivot cleared and eᵢ for its
unit vector. All arithmetic in the next display
is on individual bits modulo two.

    E(x) = x + a + (xᵢ + aᵢ)d
    D(y) = y + a + yᵢd

One voter at i is enough for E, and one for D.
Every other bit can use a different two-input
table. [Coordinates](../../Pinwheel/Collective/FlowCoordinates.lean)
verifies D(E(x)) = x, E(a) = 0, E(b) = eᵢ
for all words. In these coordinates the OR of
all bits but i is zero **only** for these two
points. Toggle i on silence to transpose them.
Set i on silence to collapse a onto b. The
[three-update program](../../Pinwheel/Collective/FlowEdit.lean)
works even if a and b differ everywhere. Equal
points need no operation.

[Elimination](../../Pinwheel/Collective/FlowEliminate.lean)
works on any finite support, not just a power
of two. Maintain that everything outside the
remaining list is fixed. Skip a fixed point.
A moving point x with target y in the tail
can have y exchanged with x in the output.
This fixes x without disturbing the invariant.
Append that exchange to the solution of the
smaller problem. If y lies outside the tail,
y is already fixed. First collapse x to y,
then apply the smaller solution with x fixed.
At most one edit per point. No minimum claim.

For a dense input table a straightforward
implementation maintains the current images
as they are permuted. A naive full scan after
each swap is quadratic in the number of rows.
Keep a permutation of *output labels* and its
inverse to swap two labels in constant many
word operations. For the yet unprocessed rows,
a collapse requires no change to those labels.
A single pass therefore suffices to synthesize
the edits in this representation. Emitting each
edit still takes work linear in the bit width.

### Why the costs are different

* At q = n+4 the counting bound requires
  t ≥ n·2ⁿ/(q·log₂12+2) for the hardest program.
  The compiler thus has the right asymptotic
  length for linear width. The guard instruction
  is constant. Its TX program is not. A single
  site needs 8N+13 bits for N active slots
  including the ordinary setup and query.
* The [split tape](../../scripts/collective/duplex.py)
  and [16-bit count](../../scripts/streaming_transport.py)
  cap N at 8,190. The conservative whole-table
  bound of 2+45·2ⁿ fits through n = 7. At most
  181 full three-instruction edits fit with
  setup and query. This count alone does not
  establish schedulability.
* At width eight the earlier k = 5 layout takes
  112 sites and 57 slots per table. The new
  bound takes 12 sites and up to 11,520 slots
  **before** setup. A single transposition
  takes 45. Compiling a dense table on a host
  can couple many program positions to one
  changed truth-table bit. The earlier layout
  lets each entry live at a fixed coordinate.
* This is a uniform worst-case construction.
  Directly describe a structured update whenever
  possible. For example, if all other bits are
  to be toggled on a vote of one named bit,
  use one conditional instruction.

Builds `flow-proof-56..59`. The final joint
axiom check covers elimination, state, time
and RX with at most the three standard axioms.
The Lean compiler uses lexicographic rows and
the first differing bit. Test packet agreement
separately from finite semantic comparisons.

## Reducing compiled programs

Implement the in-place compiler alongside the
existing register and logic emitters. Compare
whole private programs with independent Lean
schedules as well as all outputs at two bits.
Keep a switch for the unoptimized theorem
schedule. Allow shorter conditional forms and
see if adjacent updates are realizable by just
one OR at **any** choice of voters.

A candidate mask need not be guessed. If a
particular output is nonconstant after fixing
its own bit, the varying part must be the OR
or NOR of the other voters. Test each single
input change from a zero background. The set
of sensitive positions identifies the mask
apart from possible inclusion of that output
itself. Check both candidates for sufficiency.
For two successive updates, try computing
reachable OR values under fixed local inputs
by combining constant-size sets. This should
avoid enumerating the data cube. Test against
exhaustive search with small masks. Preserve
counterexamples where agreement on isolated
edits is insufficient.

Do all schedule comparisons after the fleet.
Use only the previous finite and local proof
budgets. Set new pin budgets separately.

[in_place](../../scripts/collective/flow_inplace.py)
selects the fixed-length templates explicitly.
[Reduction](../../scripts/collective/flow_reduce.py)
is optional and is only for the positive OR layout.
[Independent tests](../../test/test_collective_flow_inplace.py)
include every map on two bits, seeded samples through
six bits and exhaustive masks for 1,096 random
neighbors. The candidate replacement may change
traces, dates, length and all private programs.
