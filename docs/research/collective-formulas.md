# Pricing a formula before programming it

Opened at `31783546`. Use the [two-owner offers](collective-options.md)
as a test of composition. Let one leaf be an AND of
two private bits. Permit NOT and binary AND on disjoint
inputs, hence OR by duality. No bound on nesting.
Can we calculate the **exact** deterministic worst-case
serial communication cost locally at each operation?

## A candidate calculus

Give each subexpression two numbers, its counts of
active positive and active negative rows. A row is
the vector of answers, fixing one owner's input and
ranging over all choices at the other. Remove duplicates.
For the positive count remove the all-zero row, if any.
For the negative count remove the all-one row, if any.

* A leaf gets (1,2). Negation swaps the two numbers.
* For AND, multiply the positive counts. A false
  constant row is present if either operand has one.
  In that case the negative count should exceed the new
  positive count by one. In the other case it should be
  smaller by one. Track the value on the all-zero input.
* With counts a,b try to prove the exact costs are
  ⌈log₂ max(a,b)⌉ for a single requester and one more
  for both. The sender can always give an index of its
  row. An arbitrary interactive protocol might conceivably
  be much shorter.

The rank method for AND-functions is classical, e.g.
[Knop et al., Claim 4.1](https://arxiv.org/pdf/2010.08994#page=13).
Here seek a direct certificate in Lean using the
[previous binary conversation](collective-relations.md).
Show that one can isolate each active row using XORs
of columns. Then positive and negative answers require
separate budgets when both parties must know the result.
Try to make these certificates compositional. Find
counterexamples if reusing an input breaks the argument.

## Window target

For one requirement, accept if the demand bit is missing
or any approval bit is present in the intersection.
With m options predict (1+2^m, 2^m). For k requirements
multiply the positive counts. Across N alternative windows
multiply the negative counts. Thus test

```text
       C = 1 + ((1 + 2^m)^k − 1)^N
```

different private summaries, matching the [order model](collective-dimension.md).
An all-waived window anywhere collapses a whole table
to a single summary. If the affirmative and negative
ranks are C and C−1, the interactive lower bound would
meet the fixed-index protocol exactly. No timing, speaker
identity or silence can convey a free bit in this
comparison. Count separate timing and bandwidth costs
for a real implementation.

Keep the [pin study limits](collective-options.md#proposed-pin-experiment).
Use one proof worker for development and the existing
Std-only proof base. Check the arithmetic of the chosen
example without listing its enormous input space.

## Result

[Rated.cost](../../Pinwheel/Collective/FormulaDialog.lean)
establishes the two exact costs above for any certified
table with more than one private class. A constant answer
costs zero even if both endpoints need it. The following
operations **produce** certificates.

| Operation | Distinguished answer v | Private classes c |
|---|---|---|
| AND of two private bits | false | 2 |
| Negate | flip v | unchanged |
| AND on independent inputs | v₁ AND v₂ | a₁ a₂ + [new v is false] |
| OR on independent inputs | v₁ OR v₂ | b₁ b₂ + [new v is true] |
| Surjective change of input representation | unchanged | unchanged |

Here a = c − [v is false] and b = c − [v is true].
The distinguished input gives the same answer v against
every opponent. For the raw AND leaves one can take all
zeroes. After a change of representation use a preimage.
Inputs to the two branches of a binary gate must vary
independently on each side. For instance, replacing both
operands of OR by the *same* AND leaf still gives two
classes. The independent rule would predict four.

### Why one-way indexing is optimal in this family

[FormulaIndex](../../Pinwheel/Collective/FormulaIndex.lean)
keeps a list of representative inputs, a normalization map
and a linear certificate. With the all-ones column allowed,
each test “is this input in class i?” must be an XOR of
answer columns. Thus rows in different classes must differ
somewhere. [Classes](../../Pinwheel/Collective/FormulaClasses.lean)
also proves the converse. Negation preserves the certificate
by adding the all-ones column to each column being used.

1. [Selector](../../Pinwheel/Collective/FormulaSelector.lean)
   removes the extra column for every active class. If v
   is true that column already occurs. If false, evaluate
   an expression for a nonzero-class indicator on the
   distinguished input. The result and every original
   column vanish there, so the constant cancels. The
   selector still works if all its terms are masked by
   the same other condition.
2. For AND, form the product of the two active lists.
   First isolate a left class while masking by a chosen
   right answer column. Now isolate a right class under
   that left mask. Every active pair can be isolated this
   way. The inputs outside this grid all give the constant
   false answer. Their indicator is the complement of the
   sum of the active indicators. These are disjoint, so
   XOR is sufficient. [Product](../../Pinwheel/Collective/FormulaProduct.lean)
   and [Full](../../Pinwheel/Collective/FormulaFull.lean)
   establish this construction. [Input](../../Pinwheel/Collective/FormulaInput.lean),
   [Count](../../Pinwheel/Collective/FormulaCount.lean) and
   [Array](../../Pinwheel/Collective/FormulaArray.lean) give
   the composition rules.
3. The active indicators restricted to their representatives
   are an identity matrix. Hence a generators are needed
   for the positive columns, b for the negative ones.
   Each leaf of a deterministic conversation supplies
   at most one generator for each side. If both parties
   must know the answer, independent local decoders
   still force a constant result on each reachable leaf
   rectangle. The two sets of generators must then share
   the leaf budget. See [Rank](../../Pinwheel/Collective/FormulaRank.lean)
   and [the local decoder proof](../../Pinwheel/Collective/CrossingLocal.lean).
   A tree of depth d can have at most 2^d leaves.
   One requester thus needs 2^d ≥ c, both need
   2^d ≥ a+b = 2c−1. For c>1 rounding gives exactly
   one extra bit. To attain both bounds send the index
   of a normalized input and, if needed, one reply.

This works with free local computation and arbitrary
deterministic interactive questions. A bit must be sent
at each fork. It says nothing about free silence, variable
timing, randomization, simultaneous signaling or multiple
wires.

### Arithmetic on the application

[Options](../../Pinwheel/Collective/FormulaOptions.lean)
proves the predicted expression for arbitrary m and positive
N,k. Each private input includes the demand and m approval
bits. Unused approvals when waiving can be ignored. There
are 1+2^m resulting choices per requirement. An entirely
waived window gives success against everyone, even if the
other windows fail. All such tables contribute one class.
All products of nontrivial windows are distinguished.

For **512 windows, eight requirements, two options**,
c = 390624^512 + 1. The index needs **9,511** bits.
Both parties knowing the Boolean answer costs **9,512**.
The numerical proposition `Formula.size` checks directly
in the kernel. This is the cost of deciding existence.
Having to report the first success as well cannot lower
it.

## Can both sides learn *which* window at the same cost?

Opened at `722c4c83`. With 512 windows, eight requirements
and two options, both-knower existence costs exactly 9,512
bits. Returning the number as well might seem to cost up
to ten more. Try this split before charging the board for
a stronger output.

1. Alice sends the first 4,090 base-five private entries
   (511 windows and *two* requirements in the last).
   They fit in 9,497 bits.
2. Bob now knows if any earlier window works. He may
   also know already that the last window cannot work.
   Reserve 512 short codes for these terminal cases.
   Otherwise send his own remaining six base-five entries.
   512 + 5^6 ≤ 2^14.
3. Alice returns one bit to resolve the last case.
   Total 9,512. For one requester simply send all 4,096
   entries within 9,511 bits.

Try to prove correctness in the conversation model.
For lower bounds convert the reported first index to a
decision. Success here does not require exhibiting the
joint implementations. Use the same local limits as
the window experiment.

### Yes, at these dimensions

[OptionsAnnounce.exactDate](../../Pinwheel/Collective/OptionsAnnounce.lean)
checks the exact same 9,511 and 9,512 worst-case bit
counts for the full index, using n to indicate absence.
[Talk](../../Pinwheel/Collective/OptionsTalk.lean)
allows adaptive binary trees with separate final
decoders. Project any decoder to the predicate “index
below n” to obtain the decision lower bound.
[Block](../../Pinwheel/Collective/OptionsBlock.lean)
realizes finite words as sequences of individual bits.

The protocol above works. The split inside the last
window matters. Sending all complete windows first,
including a final reply with the number, would give a
weaker upper bound. The actual two-word costs satisfy

    5^4090 ≤ 2^9497
    512 + 5^6 = 16137 ≤ 2^14.

End with a single bit from Alice. It says whether the
answer is the last window. For any earlier answer, or
a known failure, Bob already transmitted that answer
and the last bit is constant. [Codes](../../Pinwheel/Collective/OptionsCodes.lean)
counts symbols and [Switch](../../Pinwheel/Collective/OptionsSwitch.lean)
proves all three cases. The construction also gives
an upper bound at different dimensions whenever the
two capacities in `together` fit. The arithmetic equality
with the decision bound is specific to the dimensions.
[Bridge](../../Pinwheel/Collective/OptionsBridge.lean)
identifies the first index with the result of the
two-pass feedback rule, including arbitrary unused
approval bits on waived requirements.
