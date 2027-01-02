# Can timing act as an arithmetic register?

The [histogram](collective-histogram.md) required a phase
correction. A raw count depends on where the calculation
starts even when the effect after correction is independent
of that phase. Ask which calculations share this property.

Keep the [crossed guards](collective-feedback.md) with
four raw ticks per symbol. The five represented phases
are indexed by q from zero to four. An operation returns
if it gives a represented output on every such input.
Equivalence here means the same output phase and the
same two additional match counts on each starting phase.
Intermediate pulses and order of expenditure may differ.

## Questions before the proofs

1. The released symbol 1 acts by adding one to q
   modulo five, with C fees (1,0,0,1,0) and E fees
   (0,0,0,0,1). For an arbitrary operation, suppose
   it changes phase from q to r and costs C,E. Try
   the two coordinates

       U = C − 2E + J(q) − J(r)
       V = 5E − q + r
       J = (0,1,1,1,2).

   Both should add under sequencing. Is a returning
   operation interchangeable with 1 in either order
   exactly when the coordinates are independent of q?
   Must singular operations fail this test? How much of
   the original charge can be recovered at the end?
2. Are the returning operations that commute with 1
   completely characterized by two translations,
   including the carries? Can the
   [row compiler](collective-five.md#two-different-counters-on-a-single-execution)
   implement any collection of signed U,V coordinates
   selected by a union of requests up to common offsets?
   Compare with prescribing just total E on the five
   possible starts.
3. Try replacing the released symbol with an arbitrary
   program whose output permutes all five phases in a
   cycle. For the mathematical classification allow
   signed relative prices as in the compiler. Check
   whether the group of actions commuting with this
   program ever needs an extra counter modulo five.
   Compare two cycles having the same output permutation
   but different aggregate prices. Ask what is special
   about a *transitive* family of commuting operations
   and what can be accomplished with several separate
   orbits.
4. Connect the laws to the concrete 209- and 307-symbol
   histogram programs. Prove both their positive and
   negative boundaries. Use a publicly observable
   result from an earlier program, or an unknown
   five-valued result still in phase, as an input.
   Compare the number of outputs, raw ticks, fixed
   host service, control and information transferred.
   Keep one-shot tests and repeated programming separate.

Use the [same local limits](collective-histogram.md#plan-before-testing)
for this work. Check general statements and specific
finite examples in Lean where practicable. Price and
update theorems alone give no transfer, deadline,
physical or novelty guarantees. Register any new search
or public run in the owning study before executing it.

## What a release means

[ArithmeticMotion](../../Pinwheel/Collective/ArithmeticMotion.lean)
settles the first two questions. The coordinates add along a
path and are a complete description. At each q they determine

    r = (q + V) mod 5
    E = floor((q + V)/5)
    C = U + 2E − J(q) + J(r).

These formulas also work for signed prices. In this convention
a single released input during the data part of a symbol is
exactly (0,1). The fourth tick is still low. Commuting with
that symbol forces the coordinates at q and q+1 to agree.
Conversely constant coordinates are two integer translations
and commute with one another. In particular every such operation
is reversible on phase. The counts on one execution need not
equal those on another starting phase.

Summing over starts cancels the two potentials, so that total E
is V and total C is 5U + 2V. This even recovers both coordinates
from the two totals. By `programmable` and
[the checked library](../../PinwheelWitness/FiveMeter.lean),
one can prescribe a *table* of such translations, up to
adding two common fees to each execution, exactly when the
table of V's is possible as a total E profile up to translation.
Thus U may be arbitrary, while V on two levels still obeys
the [two-mask law](collective-five.md). A common fee of
(c,e) shifts (U,V) by (c−2e,5e), preserving the programmed
phase. This existence argument gives no short implementation.

## Which five-cycles carry an extra register?

Take a program G that cycles through all five phases. Let
S be its two total fees summed over the five starts. Write
F for any signed operation that commutes with G. The following
classification makes no assumption that F is initially a
permutation.

1. Write F as G taken i times followed by a uniform charge d,
   for a unique i from zero to four and a unique pair of signed
   integers d. Indeed, on any one start we can match F's phase
   by choosing i and match both charges by adding d. The other
   four entries are forced by commuting around the cycle.
   All these operations commute with each other.
2. Five copies of G pay S on *every* start and restore the
   phase. When adding i and j, carry S into the two charges
   if i+j reaches five. This is the only relation needed.
3. Equivalently, index F by its rotation i and aggregate
   charges T. The exact condition is

       T ≡ i S   (mod 5)   on both coordinates.

   Given such a pair, d = (T − i S)/5. Composition adds T
   over the integers and i modulo five.
4. If either entry of S is nonzero modulo five, T determines
   i. The group is a lattice of index five in the integer
   plane. For instance, if the E entry is nonzero, take T_E
   freely, then T_C = λ T_E + 5u for an arbitrary integer u,
   where λ S_E = S_C modulo five. Otherwise interchange
   the coordinates.
5. If both entries are zero modulo five, choose T/5 freely
   and i independently. The group is **two integers and a
   separate register modulo five**. The register is visible
   even with the aggregate charges held fixed.

The [proof of the normal form](../../Pinwheel/Collective/ArithmeticCommuting.lean)
shows that one observation from a known input phase determines
the whole transformation. This assumes accurate phase and
both actual bills, as in the
[terminal decoder](collective-readout.md). The
[residue proof](../../Pinwheel/Collective/ArithmeticTotals.lean)
checks the compatibility law, uniqueness, addition and the
exact criterion for losing the independent register. In all
cases the action is on signed tables. To build it with
nonnegative execution costs, include the price of compilation.

### Why start with one cycle?

Take any family of pairwise commuting operations that acts
transitively. This means that for each pair of phases the
family contains an operation taking the first to the second.
One can include all sequences of generators when checking
this hypothesis. Pick a member A that moves zero to one.
Its image is invariant under the family, hence is the whole
set and A is bijective. If it fixed a phase it would fix
all of them. If A squared fixed a phase it would fix them
all too, leaving an involution without a fixed point on an
odd set. Thus each phase, its successor and its second
successor are distinct. Three forward positions from any
start meet the three backward positions from any target.
A therefore cycles through the whole set. See
[ArithmeticOrbit](../../Pinwheel/Collective/ArithmeticOrbit.lean).

Consequently every such family fits the classification.
Requiring just the *phase* maps to commute would lose the
fee equations that made it work. Dropping transitivity also
matters. For example, five independent pairs of phase-dependent
fees with identity destinations all commute. A single execution
can see only its own pair.

### Programming a table

In [ArithmeticProgram](../../Pinwheel/Collective/ArithmeticProgram.lean)
the theorem `program`, given the same 24-symbol library, checks
one further condition. A table of (i,T) selected by arbitrary
unions is programmable up to common fees exactly when

* every row fits the congruence, and
* T_E as a function of supply is possible as an aggregate
  E price up to translation.

For a concrete comparison keep exactly the same rotation by
one. The released symbol has S = (2,1). For a bare rotation
take S = (0,0) with zero *relative* prices everywhere. In
the latter case the two fees d are independent of the
starting phase, and the output phase is the input plus i.
Thus one may prescribe an arbitrary update i and C bill as
functions of the union, together with **any** E bill whose
fivefold multiple passes the profile test. No extra masks
or consistency checks link those choices in the existence
theorem. The number of symbols may still be large.
