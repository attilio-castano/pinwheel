# A third plan saves a test

[The test model](collective-teams.md#exact-time-after-one-hit-per-plan)
permits arbitrary adaptive choices of two signed lines and
their polarities. The output may depend on the entire path.
Here each plan requires three roles, with two independent
potential volunteers in each. Write XAB for the first plan,
YCD for the second, and ZEF for the third. A letter is true
when either volunteer offers. Sum the plan indicators or
take the parity of that sum.

## Three plans in five tests

1. Test X and Y together. If both hold, check AB and CD,
   one test each. Check ZEF in two tests with at most
   one hit, by asking first for a vacancy at Z. Total
   five tests and four hits.
2. On a miss, at most one of X,Y holds. Test **(X or Y)
   and Z**. One inverted line pools both roles. If the
   test hits, check EF and distinguish which of X,Y is
   present by asking for a vacancy at X. Check just the
   chosen plan's remaining pair. This path also fits
   five tests and four hits.
3. After two misses, test whether both X and Y are
   absent. If so only ZEF is left. Otherwise Z is
   absent. Identify the one active role among X,Y
   and check its remaining pair.

Both bounds are sharp together. The [role adversary](../../Pinwheel/Collective/PassiveSettle.lean)
needs T ≥ ⌈9/2⌉ and T+k ≥ 9. In particular a third plan
costs only **one more test** than two. Part of the work
of identifying a survivor can be shared with a different
job. All input access in this algorithm uses existing
tests. Choosing the next question adaptively is free
in this model.

## Why two plans cannot take three tests

This argument needs only 3⁶=729 rosters. Give each role
three states, empty or exactly one of the two volunteers.
Use arbitrary literals of either sign on each resolved
line. For a line reading high, their conjunction will be
called a cube. Whenever one literal can be false, it can
be false in some **filled** state of its role. Thus a
nonconstant cube can be forced false by fixing one
role filled.

### Tight paths

Separate a test into two sequential cube questions. Ask
first whether one line has the required level. A mismatch
skips the other line. One may put **either** line first.
Let m roles be free with all others fixed, and suppose
that from every all-filled choice, emptying any one
free role changes the answer. Both target functions
have this property when every still possible plan has
all its other roles already filled.

At least m cube questions are needed in the worst case.
Whenever possible force a cube false by fixing a single
free role filled. If it is constant spend no role.
No answer can be returned while a role remains free.

At equality every all-filled input follows the path
of false cubes. On this path each question tests
**exactly the vacancy of one new role**, on the domain
remaining after earlier roles were fixed. Here is a
proof by induction on m.

* The first cube is nonconstant. Fix a filled state of
  a role i violating one of its literals. Induction
  applies on the false branch with m−1 remaining roles.
  For every choice of their filled states this gives
  a path of m false cubes, including the first.
* At such a roster, each cube can turn true on emptying
  at most one role, since every violated literal would
  have to be repaired. All m changes must be detected,
  one by each cube. So emptying i must repair the first
  cube, **whatever** the other filled states. Hence it
  has no effective literal on another free role and
  holds when i is empty.
* It cannot hold at the other filled state of i as
  well as at empty. On its true branch keep both choices
  for i. When another free role can violate a literal,
  fix that role filled. Otherwise the question depends
  only on i, which can then be fixed filled. This still
  requires m questions after the first.

In particular, in a tight tree of **paired** tests the
first test must ask for **two distinct filled roles**.
Each input alone must be a vacancy test on its false-cube
path since either can be put first. Its polarity must be
inverted since short-circuiting at a filled role would
waste the other question. Testing the same role twice
would also waste a question.

One further consequence matters. If a cube is the vacancy
test for a role after other inputs have been fixed,
**any** filled state of that role alone forces the
original cube false, including outside the restriction.
Its active literals are still present.

### No internal pair

Six roles and three tests are tight. On successive hits,
a plan with one role remaining can never be finished.
When the test uses that last role, set it empty. This
forces a miss by fixing one role and leaves the other
roles sensitive, too many for the remaining tests.
An opening pair from the same plan would create just
such a singleton on a hit. The first test therefore
asks X and Y, after relabeling.

### A miss leaves an ambiguous choice

Assume X and Y cannot both be filled. Two tests remain,
say L and M together, followed by one final test chosen
according to the result. Fix Y empty and C,D arbitrarily.
Three roles X,A,B are still free. Neither L nor M can be
constant false on this restriction, since the final test
has only two questions.

This also applies with the plans exchanged. So a
positive input in this test can use **no positive
literal**. If it required any volunteer to be present,
fix that volunteer's entire plan empty and the test
would be forced to miss. Now every possible hit of L
and M can be witnessed using at most two occupied roles.
Preserve one violated literal per inverted cube, empty
all other roles and any positive inputs stay true.

Suppose L is constant **true** when Y is empty and
C,D are fixed. Then M and the two inputs of the final
hit test are tight for X,A,B. They must test those three
roles for fullness, one each along the successful path.
Each of A,B when filled forces its own corresponding
input true even if the other plan changes.

Switch sides. Fix X empty and A,B filled. Now Y,C,D are
free. If one of A,B forces M then only L is left in the
first test. Tightness would require both inputs of its
hit continuation, but the other of A,B forces one of
them. If instead A,B force both inputs of the final
hit test, any hit of L and M must report success. Yet
we can witness such a hit with at most two of Y,C,D
occupied, keeping the fixed X,A,B. So there can be no
hit, again leaving only one test for three roles.

Thus neither input of the first remaining test can become
constant by fixing either inactive plan. No literal can
mention A,B,C,D, as such a literal could be falsified
by a fixed inactive plan. The first test depends only
on X,Y. At filled X and empty Y the selected final test
is tight for A,B and reports success whenever both are
filled. At empty X and filled Y it must serve C,D.
These have to be different continuations since A,B can
be filled with C empty. With both X,Y empty, one of
these continuations must be used even when A,B,C,D are
all filled. It would wrongly report success.

## Further checks

Apply the [finite search limits](collective-teams.md#the-first-unresolved-odd-case)
to an independent check of this small obstruction. Try
to certify an even smaller subdomain. Prove the positive
construction and its hit budget in Lean. For larger p,
consider collecting a group whose first roles are
mutually exclusive. Its presence is still one line.
Find the best way to combine such groups and compare
with identifying all the occupied first roles before
looking at the rest. Charge the later pair checks and
the cost of identifying a survivor. Try to separate a
bound for this strategy from one for unrestricted
adaptive tests. For searches of the abstract plans
use the existing local limits and keep at most two
million live records per partition. No device simulation
in this comparison.

### A whole interval of exact costs

[Passive.triple](../../Pinwheel/Collective/PassiveTriple.lean)
builds the menu, checks the branch answers for arbitrary
rosters and composes its measured budgets. Bundle m
disjoint triples of plans among p, with 0 ≤ m ≤ ⌊p/3⌋.
Check the other plans separately at two tests, one
hit each. This uses T=2p−m and k=p+m. Theorem
`threeRoles` proves optimality for every hit budget
from p through ⌊4p/3⌋. For p=3 the lower bound of five
tests holds even with unlimited hits. This theorem
does not prove the two-plan impossibility above.

### Even numbers of plans

[The last cross between untouched triples](collective-even.md)
forces one additional test above the elementary bound
for **every** positive even p. In particular the
construction above also settles p=4 and 6 even with
unlimited hits. The stronger lower bound is a written
proof. It uses no solver results.

## Independent check of the unresolved branch

[The DIMACS encoder](../../scripts/collective/team_tree.py)
gives each node a free choice of every signed literal
on both lines, and one polarity per input. It even
allows contradictory literals and arbitrary leaf
answers. For each roster, Boolean variables collect
literal violations, resolve each input, then take
their conjunction. For each path, either a decision
diverts from the path or the reached leaf has the
required parity. Internal nodes are independent, so
a nonuniform adaptive strategy can be padded out to
full depth without changing its result.

The two-role control at depth two had 3,946 variables
and 23,296 clauses. Z3 returned a tree. Its decoded
questions computed the right answer on all 256 inputs.
[The unit tests](../../test/test_collective_tree.py)
also encode the independently written two- and
five-role examples and check the complete clauses,
model recovery and deliberate leaf errors.

For three roles the unrestricted 729-roster query
timed out at 240 seconds. Use the proved opening
pair from two different plans. Consider just its
miss branch. There are 20 states per plan with at
most one vacancy, including four where the designated
opening role is vacant. Thus 20²−16² = 144 rosters
in this branch. With two tests left and arbitrary
leaves this gives 2,314 variables and 16,560 clauses.
Z3 reported **unsatisfiable**. This check uses the
opening argument. It does not on its own prove an
unconditional lower bound over 144 rosters. The full
mathematical argument above is independent of Z3.

From the repository root choose an unused DIMACS
path and a local solver, for example

```sh
PYTHONPATH=scripts python3.12 -B -m collective.team_tree "$path" --holes 1 --miss
z3 -T:90 -dimacs -st "$path"
```

For the satisfiable control use `--width 2 --all`
with a fresh path. Save the solver output, then
repeat the encoder command with `--z3-model "$log"`
to replay the tree.

A second unrestricted check used Yices 2.7.0 on
all 400 rosters with up to one missing role per plan.
It reached the 180-second cutoff. Neither timeout
answers a mathematical question.
