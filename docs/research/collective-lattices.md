# A single question about a finite lattice

Opened at `49302d1b` after the [arbitrary question compiler](collective-queries.md).
The distinction between plain meet and computation with
feedback needs care. What can **already** be represented
using one Boolean question and passive wires? Is there an
exact cost, and where does adding an instruction help?

## Problem

Fix the electrical operation to be bitwise AND. Imagine a
system whose answer after the current pool is a single bit.
Call two histories equivalent when *every continuation*
produces the same bit. Which finite lattices can occur as
these future equivalence classes, ordered by their meet?

Use the restricted offer model with one requirement, either
waived or demanded with no grants. Live sets then **are**
the failure sets. There is no private auxiliary bit.
Each participant can supply any subset. Charge raw positions,
reusable canonical levels, arbitrary decoders, and serial
interactions separately. Do not assume that an algebraic
construction produces fast host code.

### Conjectures to challenge

* Every finite lattice. Take a union representation and
  reduce an arbitrary raw set to the largest representable
  subset inside it. Use the [parity construction](collective-queries.md#executable-compiler-and-converse)
  or colour each join-irreducible differently from its unique
  predecessor. Are these the **only** constraints on a colour?
  What is the exact number of valid questions?
* Try one raw position per meet-irreducible, and separately
  one canonical bit per join-irreducible. Try arbitrary
  chains by grouping comparable tests. Which lattice
  constructions separate these costs most dramatically?
  Do these formulas survive if some input codes are unused?
* Can a simple rule turn this representation into a protocol
  that computes useful information as it communicates?
  Investigate the cost of computing both ways round,
  including timing, state, output time and control.
* Enumerate small instances and independent witnesses of
  minimality. Look for counterexamples where intrinsic
  lattice operations differ from ordinary set intersection
  or union. Keep the small [resource limits](collective-order-statistics.md#comparison-and-risks)
  for analysis, one search per time, below two million live
  cases per partition. Any new pin experiment will specify
  its own budget first.
