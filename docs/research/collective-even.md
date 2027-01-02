# Why another pair cannot hide the missing question

[The two-plan obstruction](collective-triples.md#why-two-plans-cannot-take-three-tests)
suggests an issue for larger numbers of plans. What if the
next question needed to distinguish the plans can be paired
with one from another job? In fact an **untouched triple**
does this beautifully. Here is an argument that a stock of
jobs of size **two** is insufficient.

For any positive even p and three roles per plan, count
and parity both require at least

    3p/2 + 1 paired tests.

This is a mathematical argument, separate from the Lean
bounds. The model is [the same adaptive one](collective-teams.md#exact-time-after-one-hit-per-plan).
As before allow arbitrary signs on individual volunteer
bits, either polarity on either line and arbitrary branching.
Use only the empty and two singly occupied states per role.
No restriction on the number of hits. A lower bound for
parity also applies to count.

## Rules for the proof

1. Charge a test two **questions**, one per line. Each
   question reads a signed conjunction (a cube) or its
   complement. Short circuit in either order. A test
   has a hit branch when both inputs pass.
2. On a domain with m independent free roles, suppose
   emptying any one role from any fully occupied input
   changes the output. At least m questions are needed.
   By [tightness](collective-triples.md#tight-paths),
   if exactly m are available the fully occupied rosters
   follow the same path of **false cubes**, one vacancy
   question per role. All complete pairs along this path
   are tests of two filled roles and follow the hit branch.
3. A line assigned to role i on a tight path tests just
   its vacancy on the entire free domain, before any path
   restrictions. Indeed, earlier roles may have *either*
   filled value and still reach it. No literal of such
   a role can occur in a cube true when i is empty. All
   other later roles can still vary freely. Fixed inputs
   outside the domain can occur as literals. In particular
   filling i forces this cube false **globally**.
4. Thus the *same* continuation cannot be tight on two
   domains if a free role on one is fixed filled on the
   other. Both fully occupied paths would visit the same
   cube, constant false in the other domain, wasting a
   question. With a lone line left in a partial test, use
   the same polarity on the two paths. Both take its
   false-cube branch.
5. Any test can be settled by filling at most two free
   roles. Resolve the first cube. If a literal can be
   violated, fix one role filled to violate it. Otherwise
   the cube already has a fixed value. Repeat with the
   second cube.

## Two residual problems

Keep s shared roles partitioned into jobs of size one or
two. Add the parity of the completed shared jobs to the
requested output modulo two. Fixing a shared role filled
removes just that role. Setting it empty drops its whole
job. A finished job adds only a known constant. None of
the bounds depend on such constants.

There are two sets of private roles A,B and C,D. In
both problems one can fix the inactive private roles
arbitrarily and apply tightness on the active side,
including all shared roles.

| Problem | Private contribution | Independent roles on a side | Claim for questions 2T |
| --- | --- | ---: | ---: |
| Choice | A and B if a known pair of selector settings chooses left, C and D at the other setting | s+2 | ≥ s+4 |
| Ambiguity | XAB or YCD under the promise that X and Y are never both filled | s+3 | ≥ s+5 |

In Choice the selector setting is **part of the input**
and may be tested. Its two possible values are known.
For Ambiguity, the left domain fixes Y empty and C,D
filled in any chosen way, leaving X,A,B and the shared
roles free. The right domain is defined symmetrically.
They overlap when both X and Y are empty.

For either problem, tightness simultaneously on the
two sides is impossible by rule 4. Suppose just one
additional question suffices. These are the only cases
to exclude, since question counts are integral. Neither
problem can have a constant first **test** on either
side, as that drops two questions without fixing an
active role. Moreover, the same first result cannot
be forced by setting at most one free role filled on
each side. The continuation would be tight on both,
and on each side at least one of its two private roles
would remain free against a filled role opposite.
The fixed roles and their values may differ by side.

### Choice

Induct on s. A positive cube in the
first test can have no literal on a private or shared
role. An inactive private role could violate it for
free. A shared role could violate it on both sides at
cost one each. Any selector conditions must always pass,
so this would leave the other line tight on both sides.
Thus we may take both lines inverted.

If a first line can be fixed on either side by the
selector and inactive roles alone, its value has to
pass. On that side, the other line followed by the hit
continuation is tight. The remaining all-hit path now
uses all the active roles, one per line. Switch sides. Fill the newly
inactive roles and the shared roles. This forces *every*
line along that path except possibly the first fixed
line. If this line can pass on this side, it can pass
by one violated literal with the shared roles filled.
There is still an unused active private role, which can
be emptied. The output along the path would wrongly
include a private success. If it cannot pass, the first
test always misses on this side. Neither is possible.

Consequently the first lines can depend only on shared
roles. A literal of an inactive private role could be
violated by a filled setting, and a selector literal
is fixed on each side. Rule 5 settles the test at cost
at most two shared roles. This leaves the same problem
with at most one spare question, contradicting induction.
With no such roles left the test is constant.

### Ambiguity

Again induct on s. If a first result can be fixed by
assigning shared roles alone at a cost of at most two
roles, use induction. The cost counts the whole dropped
job when setting a role empty. This is where the size
limit on the other jobs matters.

**A positive line.** As in Choice no literal can mention
a private tail role (A,B,C,D) or shared role. Only
negative literals on X,Y are possible, since either
selector can be fixed empty for free on one side. A
tautology leaves the other line tight on both sides.
Two positive lines can be combined into one, also
impossible. Negatives on both X and Y give cheap misses
on both sides. By symmetry assume just a nonempty set
of negatives on X.

* With X empty, the other line is tight on the Y side,
  so it is a filled-role test there. Its only possible
  additional triggers are positive literals on X.
  In particular A,B can each be fixed either way while
  filled and cannot contribute. With a filled X violating
  the positive line, the miss continuation is tight on
  A,B and all shared roles. Whenever those are filled
  and the first test misses, it therefore reports the
  private success as well as the shared successes.
* The other line cannot be assigned to Y,C or D. Empty
  that role on the Y side, keeping A,B and the shared
  roles filled. This forces just such a miss without a
  private success. So it tests a shared role. No extra
  X trigger can pass while the positive line passes,
  since that would give a cheap hit on the X side as
  well as on the Y side. Empty the shared role. The
  whole test must miss, and at most two roles are lost.

**Two inverted lines.** View each as an OR of signed
literals. First suppose one line L can be forced true
by fixing X empty and A,B filled. The remaining line
and the entire hit continuation are tight on Y,C,D
and the shared roles. Mark the line assigned to Y on
this path as F. Switch sides and fix Y empty and C,D
filled. In this restriction F depends only on X,A,B
by rule 3.

If L and F can hold together, they can do so with all
shared roles filled. Indeed F depends on no shared role,
and a single literal suffices for L. Every other line on
the path is now forced by a filled role. At most two of
X,A,B were needed to witness L and F, so the third can
be empty. This contradicts the private success reported
on that path.

Otherwise L and F cannot hold together. If in the same
test, that test always misses. If in different tests,
force the earlier tests to hit by filling at most one
role per line. For L pick a single violating literal
of its cube (it cannot be constant false). Every other
line before F can be forced by a filled shared role or
is already forced by C or D. Even a shared role used to
force L still serves its own line. At the pair containing
F the miss is now free, wasting two questions on the X
side. This is impossible with only one to spare.

Thus neither input can be forced by inactive private
roles. Each is an OR of positive X,Y literals and signed
shared literals. The following exhausts the possibilities.

* If both contain shared literals, try forcing both by
  such literals. Distinct roles cost at most two. If
  the same role is used, compatible requirements on
  its two bits can also be met, possibly by dropping
  that whole job. The only conflict is opposite literals
  on the same bit. Hence the only remaining case has
  exactly one shared literal per line, on the same bit
  with opposite signs.
* In this conflict case fix that role filled so one
  line passes. The other uses just selectors. If it
  can pass on either side (by a suitable filled X and
  separately a suitable filled Y), require one such
  selector active and the other empty. This is Choice
  on s−1 shared roles with only s+2 questions left.
  Otherwise this setting forces a cheap miss on at least
  one side. Repeat with the bit reversed. Cheap misses on
  both sides are impossible. If the same side is missing
  from both lines it can never hit.
* Finally let one line use only selectors. It cannot
  fail on *any* filled X with Y empty. Otherwise the
  miss continuation is tight for A,B and all shared
  roles. It would report a private success with both
  selectors empty and all other roles filled. Likewise
  for Y. Force the other line by a shared literal, if
  available. Restrict to one filled selector or the
  other. This again gives Choice with at most one
  spare question. If both lines use only selectors
  the reduction needs no shared role.

This proves the two residual bounds.

## Return to the plans

Suppose a tight tree exists with 3p/2 tests. Follow
the hits. Each pair uses two distinct roles. As in the
[two-plan case](collective-triples.md#no-internal-pair),
no plan can ever have just one role left. Thus each hit
either finishes a pair or touches two as yet untouched
triples. At the last test of the second kind, use the
**miss** branch. The two new triples give Ambiguity,
and all remaining jobs have size two. With s other
roles there are s+4 questions left. This contradicts
the bound s+5.

For p=4 and p=6 this makes the triple construction
optimal even with unlimited hits at seven and ten tests
respectively. Checking each plan separately with an
optimal pair of tests costs eight and twelve. This argument
gives no matching construction at every even p.
