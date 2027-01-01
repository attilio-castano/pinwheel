# How many sites does a register need?

January 1, consolidation at `6583569d` with the
[exact roster result](collective-crews.md#any-membership-reduction-with-no-extra-sites).
Keep the [same budgets](collective-language.md#comparison-contract)
and the ongoing fleet driver. One local proof thread.
Then test by enumeration at small widths, independent
packet comparison and clock replay after the fleet.
Plan connected testing separately. Preserve missed
resets, service assumptions, costs and counterexamples.

## A core to try

A direct bit is permission to offer. Zero is an A hold.
Use one target mask, one set of eligible speakers and
one time per instruction. Renew the other hold. If
nobody answers, either renew or expire the chosen
hold. This makes three states per person and just
**one effective public answer per step**. With fixed
renewal of A we can already select arbitrary subsets
of the live population. With no B listening we know
[even a permutation is severely restricted](collective-language.md#a-forbidden-pair-regardless-of-the-number-of-helpers).

Now let A lapse too. This is harder than it looks.
A fully absent roster is silent and cannot awaken
selectively. The very first lapse of A makes it
collide with an ordinary full roster unless we do
something beforehand. Try to generate an entire
finite transformation monoid with **no other sites**.

## An exchange using the empty roster

Write 0 for empty, U for full, i for one person
(also the singleton) and V for any proper nonempty
set containing i. Try this permutation.

    0 → U → V → i → 0

If V is i, use the three-cycle 0 → U → i → 0.
If swapping just 0 and U, drop both middle steps.

1. Mark the full input and only that input by keeping
   **everyone on B**. This takes the exact test and
   a flip of the group permission. Nobody else should
   be on B. Zero has no one to mark.
2. Everybody except i can put i on B. Use a **kept**
   B marker. Then let all ready people offer on A
   with only i listening. **Expire A**, keeping B.
   An empty input becomes full. A full input is still
   on B. A lone i has just retired. Every other group
   still has at least one free person and only i among
   its members could be on B.
3. Flip permission with an everyone-to-everyone vote
   on B with expiry. The only free roster should
   be the original full one. There are now two
   representations of U, distinguished by permission.
   All other nonempty rosters are temporarily blocked.
4. Open the original V too, keeping the two codes
   for U distinct. Among current memberships first
   admit those without any outsider to V. Overwrite
   their permission with yes. On U there is at least
   one outsider so both previous answers must survive.
   Next require every singleton in V. This should
   act identically on either version of U, pass V,
   and block all other groups.
5. Free outsiders put V except i on B. Renew B.
   At the usual A award retire everyone free except i.
   The original U retires exactly its outsiders.
   V retires everyone but i. Drop all B holds.

Try factoring out V for the shorter cycles and
compose with an inverse shorter cycle to obtain
each transposition with U. The existing
[elimination algorithm](collective-inplace.md#the-coordinate-calculation)
would suffice to assemble any map. Compare with
the n+4 compiler, charge every question and
convert the schedule to genuinely single-side votes.
Test the roles of a kept marker, two distinct hold
times, a broadcast convention and the direction
in which a release is allowed. No claim about
unbounded physical size or a programming language
with dynamic host decisions.
