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
