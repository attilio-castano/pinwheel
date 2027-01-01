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

### A simplification before coding

Try dropping i **entirely**. Use step 1. At step 2
have everyone offer A, nobody listen, and expire A.
Then step 3 gives

| Original X | Present membership | Free to speak |
| --- | --- | --- |
| Empty | U | Nobody |
| U | U | Everybody |
| Proper nonempty X | X | Nobody |

Step 4 stands. In step 5 let outsiders hold **all**
of V, then retire all free and release B. Predict
the cycle 0 → U → V → 0 for **any** proper nonempty
V, the exchange of 0 and U for empty V. Following
the cycle with the latter exchange swaps just U
and V. This is simpler than juggling a single
bidder's position. Test it first.

## The three-cycle works

Use the simplified construction. The four-way proposal above is
unnecessary and untested. In fact steps 3 and 4 start with two
inversions that cancel. Here is the whole program. Each row in
the pseudocode consumes one slot unless expanded.

    B test full exactly, all free on success        ≤ n+2
    B expire U → U                                 invert
    A expire U → 0                                 wake
    B expire (U−V) → U                             admit
    for i in V
        B expire {i} → U
        B expire U → U
    B keep (U−V) → V                               protect
    A keep U → U                                   retire
    B expire 0 → 0                                 clear

A positive answer is OR over **free speakers**. All free listeners
go on the named hold. Existing holds stay. On silence the
named holds all clear if the instruction says expire. There
is never a second effective vote in these instructions.
The exact test uses the [pivot construction](collective-crews.md).
Every vote in it also uses just B. Stripping the A fillers
preserves the states, **possibly changing the bill**.

| Input | After wake | After admit and the loop | After protect | Final |
| --- | --- | --- | --- | --- |
| Empty | U free | U blocked | U blocked | U |
| U | U blocked | U free | V blocked, outsiders free | V |
| Proper nonempty V | V free | V free | V free | Empty |
| Other nonempty X | X free | X blocked | X blocked | X |

A blocked roster has all members on B and nonmembers on A.
There are two distinguishable versions of U after wake.
An outsider question has a positive answer on free U, hence
puts it on B. Blocked U is silent and wakes up instead.
For any other X this same question and the following loop
leave X free exactly when there are no outsiders and all the
members of V are there. A loop iteration is an AND with one
membership bit on the permission to speak. At protect time the
outsiders of V save V from retirement only in the original
full case. Silent blocked groups stay blocked at this step.
Finally retirement removes every speaker and clear frees
those on B. For V empty omit its own row of the table.

The resulting word `turn V` costs at most `n+2|V|+8`.
Define `star V` as `turn V` followed by `turn 0`, dropping
the first word at V = 0 and both at V = U. This exchanges
U and V in ≤ `4n+16` slots. A one-way change of U to Y is even
simpler. Test full exactly, retire U−Y, then clear.
For any edit at a, exchange a and U, act on U with the
transported destination, exchange back. This covers a directed
collapse as well as a transposition, including coincidences.

Apply [the existing elimination algorithm](collective-inplace.md#the-coordinate-calculation)
without changing its decisions. At most one edit per row gives
a word of ≤ **(12n+48)·2ⁿ** slots on **n** sites for *any*
map from n bits to n bits. Enrollment and a single output probe
take two more slots. The map itself can feed another map
directly, with no enrollment or probe between them. This
uses no extra voters. The existing clock, keep controls,
meter and readout infrastructure still cost something.
The direct binary representation has no spare bit at a
boundary. Three internal states per site give it room during
a computation. No minimum site count for other encodings is implied.

| Claim | Lean entry point |
| --- | --- |
| One vote and bridge to ordered words | [Core](../../Pinwheel/Collective/FlowCore.lean) |
| First lapse | [Opening](../../Pinwheel/Collective/FlowOpening.lean) |
| Permission with two versions of U | [Permission](../../Pinwheel/Collective/FlowPermission.lean) |
| Protect and retire | [Divert](../../Pinwheel/Collective/FlowDivert.lean) |
| Permutations and costs | [Exchange](../../Pinwheel/Collective/FlowExchange.lean) |
| Conjugation, including collapse | [PivotEdit](../../Pinwheel/Collective/FlowPivotEdit.lean) |
| Table and final sample | [CoreTable](../../Pinwheel/Collective/FlowCoreTable.lean) |

Local `build/collective/flow-proof-{83..89}/` builds.
The last import check reports only the three standard axioms
for turn, exchange, universal, slots and device. The first four
concern the model. The last assumes the connected `Readout`
contract including meter, tail, service and policy. Nothing
here assumes an arbitrary length table fits one real upload.
