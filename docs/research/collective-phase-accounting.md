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
