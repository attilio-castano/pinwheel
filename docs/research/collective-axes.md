# Breaking a proved width limit by changing the questions

[At eight bits](collective-coincidence.md#the-code-is-optimal-for-these-questions),
the paired construction **needs** 32 data
columns on the first publisher, even if we
allow an arbitrary change of code. But the
theorem keeps the questions fixed. Can the
two banks agree to ask different questions
and get the same one-bit answer sooner?

## Merge the two meanings of zero

One coincidence slot for two independent
blocks, of positive widths d and e. Keep
the early question exactly as before:

    A = (dot(x₁,y₁) = 1) OR (dot(x₂,y₂) = 1).

In B only the disjunction of even tests
matters. If **any** input block is zero,
the correct B answer is yes. Neither the
position nor the side matters. So replace
both zero columns on each publisher by
the **same** question Z, whether either
block is zero. Retain a separate column
for every nonzero value of each block.

* The even bank can handle Z(x) or Z(y)
  by a separate listener for each. Instead
  add Z(y) to the right condition of every
  even listener. Try adding Z(x) on the
  left as well. For Z(x) to imply a hit,
  at least one nonzero value must have
  even dot product with its corresponding
  y block. This holds for d+e ≥ 3. Check
  the two-bit failure separately.
* Predict 31 data columns, 60 programmed
  offers, 195 devices and 70 slots at d=e=4.
  Require A and B themselves to match the
  old pair at every input. Record that the
  new individual listener outputs differ.
* Try proving optimality **holding A fixed**
  with B free. A must handle two independent
  inner-product tables on the axes and reject
  the off-diagonal tables. That suggests
  2^d+2^e−2 columns. At equality, can we
  prove that some positive input can only
  gain highs when a second block becomes
  nonzero? That would contradict the need
  for both banks to give a negative answer
  on a pair of odd intersections. Try first
  with the A tests fixed, then with any
  programs yielding the A truth table.

## A more general design

Write a label x as the XOR of two members
of a fixed set S. For each member v let
one port test membership in the chosen pair
and dot(v,y) = 1. Similarly test zero. The
two groups fire together exactly when the
two answers differ. The **axes** are one
such S. Can another S lower the number of
ports even if the right alphabet grows?
This is closely related to
[additive bases and binary covering codes,
section 5.2.2](https://math.colgate.edu/~integers/z77/z77.pdf#page=15).
Count all input encoding, signal, output and
installation costs. The decomposition can be
a public lookup table, local to x.

## Scope

Start from `32edf9f8`. One Lean thread with
the current [proof and experiment limits](collective-rectangles.md#plan-and-limits)
and `axes-*` tags. Compare the actual table
and the exact pin programs where affordable.
Check all pairs at eight bits for both forms
of the axes. Check smaller cases all the way
through the slot semantics. Separate the
covering problem from compilation. Any finite
search uses at most 1.8 million live states,
50 million transitions per partition and
20 CPU minutes. Use a separate decision for
source and digital replay. Do not change the
underlying cells or machines.

## A lower bound even if all the programs change

[Axes.realColumns](../../Pinwheel/Collective/AxesBound.lean)
proves that **preserving only the value of A**
requires at least 2^d+2^e−1 data columns on
the first publisher. The two groups together
must compute inner product by conjunction.
Change either bank's programs, use arbitrary
statuses on the right, or add more listeners.
The proof still applies. It uses the eligibility
interface, a single positive coincidence and
the two truth tables for A and the product.
The value of B by itself is unrestricted.

### Saturation argument

[Compress](../../Pinwheel/Collective/AxesEarly.lean)
the first group to one rectangle per data
column. This works because the all-zero left
word can never give A. Write a left word as
(x,z) and a right word as (y,v). Partition
the rectangles as follows.

1. Take all that can receive any (y,0) on
   the right. On these right inputs the
   answer must always equal dot(x,y),
   independently of z. At least 2^d−1
   rectangles are required.
2. Of those remaining take all that can
   receive some (0,v). This second class
   has to cover the second inner product on
   (0,z), (0,v). A first-class rectangle
   admitting (0,z) would also admit a
   cross pair (0,z), (y,0), impossible.
   This leaves at least 2^e−1 more rectangles.

[These projections](../../Pinwheel/Collective/AxesProject.lean)
work for any program realizing the stated
restrictions on the axes. Suppose equality
in the sum. There are no idle rectangles.
Moreover *any* optimal OR cover of binary
inner product hits each accepted cell once.
In the [area argument](collective-rectangles.md#exact-endpoints-for-inner-product)
every inequality must be tight.
[Axes.packed](../../Pinwheel/Collective/AxesTight.lean)
proves the resulting pointwise bound.

Now fix **any** z and project the first class
by accepting x if either (x,0) or (x,z) was
accepted on the left. On the right take (y,0).
This still computes the first inner product
and costs exactly its minimum. A column high
at (x,0) must belong to the first class, since
(0,v) is forbidden on the right. Take one of
its witnesses (y,0). The pair (x,z),(y,0)
must also be covered. By [uniqueness](../../Pinwheel/Collective/AxesSaturation.lean)
in that projection it must use **the same
column**. The original high [cannot disappear](../../Pinwheel/Collective/AxesRetain.lean).

Consequently every listener, and hence both
votes, can [only gain](../../Pinwheel/Collective/AxesMonotone.lean)
when (x,0) changes to (x,z). Choose a single
one in each block and let the right word be
(x,z). The conjunction must go from one to
zero. Contradiction. This prices **one more
column** beyond the sum of the separate
one-sided lower bounds. Local builds
`axes-proof-01..08`.

## An exact match

For every split with positive d,e use one
position per **nonzero** block word, and a
[shared zero flag](../../Pinwheel/Collective/AxesZero.lean).
The positive bank is unchanged. In the
negative bank keep one listener for each
nonzero word v of each block i. Give it
precisely these two requests.

    On x accept if xᵢ = v or Z(x).
    On y accept if dot(v,yᵢ) = 0 or Z(y).

If no flags are set, each block can answer
its own [even test](../../Pinwheel/Collective/AxesValues.lean).
If only the right flag is set, any matching
left block suffices. With the left flag set
we need a nonzero v with even intersection.
There [always is one](../../Pinwheel/Collective/AxesSquare.lean)
on any block of two or more bits. Thus the
[public bank responses](../../Pinwheel/Collective/AxesMarkers.lean)
are unchanged entry by entry.

### A two-bit exception

When d = e = 1, take x = 10 and y = 11.
Both possible nonzero values have odd
intersection. The uncorrected rule answers
zero instead of one. In [this case](../../Pinwheel/Collective/AxesCorner.lean)
give the two late listeners the tests Z(x)
and Z(y) respectively, accepting any value
on the other side. This keeps the same
width and payment.

[Axes.solution and optimal](../../Pinwheel/Collective/AxesSchedule.lean)
show correctness, sufficiency of the code
and minimum data width for fixed A. The
witnesses for the actual masks work on
[both banks](../../Pinwheel/Collective/AxesCompiler.lean).
[Axes.execute](../../Pinwheel/Collective/AxesCompact.lean)
gives the receiver sample subject to the
standard connection assumptions. Builds
`axes-proof-09..17`.

| For d = e = 4 | Original | Shared flag |
|---|---:|---:|
| Data positions | 32 | 31 |
| Comparisons per row | 34 | 33 |
| Programmed offers | 62 | 60 |
| Devices with two publishers and a cover | 201 | 195 |
| Slots through readout | 72 | 70 |

Compare the projected table in each bank
on every eight-bit pair, including the zero
cases. The same output can now involve a
different number of active questions, hence
different private signals and possibly a
different drain.

### Testing both bank votes

At `4199209e`, `axes-tables-01` checks every
split through five bits and the 4+4 split.
The two bank values agree at every input.
At eight bits the joint truth table read in
row order has SHA-256
`ef4c5cf8bbf721e6a45d62f954aa0734a1d67c24d432877058de2100fff4a859`.
`axes-slots-01` covers all 912 cases through
four bits at 379,408 port transitions.
`axes-pulses-01` checks ten raw traces at
1,019,552 port ticks including both two-bit
programs. Reproduce each NAME with
`PYTHONPATH=scripts python3.12 -B -m collective.axes_trials NAME`.
For the challenger, the new samples are 1,151
and 1,155. Same two answers **32 raw clocks
earlier**. Check [elapsed time with service](collective-rectangles.md#connected-comparison)
before inferring how much of this saving survives.

### The cost with service

At `d04a6dc9` the simultaneous source model
confirmed a 32-clock change in the sample
and **56 elapsed guard clocks** saved on
each competing input. See the
[comparison](collective-rectangles.md#panel-replay).
With only two publishers and x = 15,
y = 255 both public responses are still
(A,B) = (0,1). Instead of 2 listeners
the shared flag now leaves 14 eligible. It
costs fewer installed devices but can activate
more of them. Both versions sample zero. The
two-bit error and repair give zero at 589 and
one at 593 respectively, for equal cost.

The [combined result](collective-rectangles.md#panel-result)
retains the comparison on both digital cuts,
including the timing difference and the
two-bit counterexample.
