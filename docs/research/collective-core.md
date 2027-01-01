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

## Tightening the vocabulary

Next comparison, same budget and driver. Allow just these four
instructions. Let X be the people off A and L ⊆ X those on B.
The free speakers are F = X−L. At a boundary L is empty.

| Command | Rule |
| --- | --- |
| Question S | If S meets F set L to X, otherwise to empty |
| Protect S | If S meets F add X−S to L, otherwise do nothing |
| Wake | If F is empty set X to U |
| Retire | Set X to L |

Only one mask on a late vote. Only fixed commands on an early
vote. The four-way choice is global. Test universality and
irredundance **within this vocabulary**. Cost it against
the full independent masks above. Can even enrollment be
a fixed shape with only private input-dependent bits?
Try Question on the zeros, Question U, Protect the zeros,
Retire, Question empty. Read a result by sampling a late
question and clearing, with no extra addressing modes.

Also test whether independent speaker and listener masks
on a kept B vote buy speed. Try flipping bit i when j is
absent. Leave everyone blocked unless i is present and
j absent. In that case hold everyone but i. Wake. Let
j alone protect i, retire, clear. When j was originally
present it must be on B, so it cannot add a new i. When
both were absent j must now be free, so it can add i.
A tempting unconditional version loses the distinction
between the full input and the group missing just i.
Look for a way around that obstruction, or a lower bound.

## Four commands suffice, and a tiny program needs all four

[Four.model](../../Pinwheel/Collective/FlowRosterState.lean)
proves the equations in the preceding table for **every
prefix** of a word, with the same enrollment boundary as
before. The pair of sets is recoverable from the three
holds and determines them. The only side on which authors
ever select people is B. In each slot, besides the common
opcode, a site needs at most one membership bit. This
counts source choices. The transmitted streams on this
chip still include all the control, guards and padding.

A useful sanity check is to set any previous roster to
the same proper nonempty Y. Five slots do it.

    Retire                 everybody is on A
    Wake                   everybody is free
    Protect U−Y            the outsiders hold Y
    Retire                 only Y escapes
    Question ∅             release Y

**Why five?** Start from empty and ask merely to end on
*some* proper nonempty roster with B clear. Until Wake
the state stays empty. Until Protect both sets are uniform
(all or none). Until the next Retire membership X is
uniform even if the waiting list L has become mixed.
After that, until Question, either X is uniform or L
is nonempty. Hence the ordered subsequence Wake, Protect,
Retire, Question is forced. There is no length-four word
that works for *every* starting roster. Start it on Y
itself. Wake leaves Y free. Protect leaves at least one
person free in Y, so Retire loses somebody, and Question
cannot add them back. See [forced](../../Pinwheel/Collective/FlowNecessity.lean)
and [exact_reset](../../Pinwheel/Collective/FlowResetCost.lean).

This proves irredundance in the stated alphabet with a
clean input and output. It says nothing about recoding
the commands, using hidden phases, storing a permanent
constant voter or allowing an external policy to write
a new register.

### The common compiler

Replace the full test in the three-cycle with an AND
of singleton questions at two slots per singleton.
The admission loop, protection and retirement already
fit this vocabulary. Clearing B is Question ∅. To send
just the full roster to a proper Y, test full, Protect
U−Y, Retire, Question ∅. A distinct identity branch
handles Y = U. Thus [turn](../../Pinwheel/Collective/FlowFourTurn.lean)
costs exactly 2n+2|V|+6. [One edit](../../Pinwheel/Collective/FlowFourEdit.lean)
costs at most 18n+36.

[EditCompiler](../../Pinwheel/Collective/FlowEditCompiler.lean)
is the shared argument for both backends. Supply a table
representation, prove one edit at an arbitrary value, and
bound its length. The compiler obtains the whole transformation
and price by composition. The edit itself can even be timed,
provided it satisfies the same `Moves` contract. The
[four-command compiler](../../Pinwheel/Collective/FlowFourTable.lean)
proves ≤ **(18n+36)·2ⁿ** slots for the transformation.

Load X from a fresh bank with the five slots proposed above.
Each person's two mask choices that depend on data use just
that person's input bit. If X has an outsider, the first two
questions together leave everybody free. Protect U−X then
saves X and the last two slots finish the transfer. If X
is full, Protect alone would fail. The first two questions
have already put everybody on B, so everybody survives.
Probe a result bit by Question on its singleton, metering
just that B time. Question ∅ restores the answer state.
For an arbitrary concatenation this read can be omitted
between words. [Read and restore](../../Pinwheel/Collective/FlowFourRead.lean)
adds two slots. The final RX sample is conditional on the
same physical premises with the selected meter time at 6.

Local `flow-proof-90..100`, joint import and axiom report
at 100. The nested-set interpreter uses propositional
extensionality and quotient soundness. The forced order,
five-slot optimality, two compilers, duration and device
results use the three standard axioms. No pin replay is
implied by this result.

## A speed test for the smaller vocabulary

A much stronger conjecture than a poor bound on the table
compiler. Try to show **every** clean reversible four-command
program approximates a fixed bit flip or identity, separately
at each position. Measure the number of disagreements with
the better constant choice over the full n-bit cube. The
conjectured cost is ≤ 4n disagreements per Retire command
for each position. Then flipping i exactly when j is absent
would require ≥ 2ⁿ⁻¹/(4n) Retires, against eight slots by
changing just one Protect command to allow a single independent
listener. Same n data sites, initial state, no helper, no
host prompt and a clean reusable output on every input.
Compare against existing native operation costs too.

Proposed argument, to test. A retirement leaves no free
sites. Its two equal sets must encode a permutation if the
whole program is injective. Before the last question in
such a segment only the empty input may have changed its
membership. Each Wake can only send membership to full
and the last question admits at most two versions of full.
A nontrivial earlier wake must already send empty there.

Thereafter free sites never disappear completely in a
Protect. Among a nonempty free set keep just those having
the lexicographically best sequence of mask bits. An
initially blocked group can become free only at the first
subsequent Wake. Its candidates are exactly the missing
people. This gives two different lists of priorities,
one a suffix of the other.

Pick d of highest priority in the longer list. Every
output containing d must have used the blocked branch.
Consider an output missing exactly j and k, distinct
from d. Both must have survived the shorter list. Thus
*all sites other than d tie* in that list. Activity after
the Wake can never add a bit outside d except on the
unique output missing just d. Allow also one exceptional
input, empty. Conservation under a permutation bounds
deletions as well. If the shorter list separates d from
the others, staying zero at d should cost a deletion on
another position or one of the two exceptions. Otherwise
d cannot be added except on empty. Charge the last
unfinished segment, and check the degenerate cases.

Keep the same [comparison contract](collective-language.md#comparison-contract).
Try hard to refute this, including arbitrary mask orders,
consecutive retirements, programs containing no questions,
and nontrivial starts on B. For a finite check enumerate
the reachable injective prefixes at two sites and
all possible priority lists up to four sites within
the previous bounds. Price larger samples before
running them. Preserve concrete failures.

### Eight slots with one exception to the grammar

To flip i if j is absent, run these commands.

    Question {j}
    Question {i}
    Question U
    Protect {i}
    Wake
    B keep {j} → {i}
    Retire
    Question ∅

The first three questions leave everyone blocked unless
i was present and j absent. In that case Protect {i}
leaves exactly i free. Wake leaves the roster alone,
and j cannot speak. Retire drops just i.

In every other case all original members are on B
and Wake releases their complement. Now j can speak
only if j was absent. Then i was absent too and is
now saved on B by j. Otherwise the original roster
survives unchanged. The sixth slot is the only one
outside the four-command vocabulary. The interface
is already present in [Core](../../Pinwheel/Collective/FlowCore.lean).
[Conditional](../../Pinwheel/Collective/FlowConditional.lean)
proves the eight-slot word and its inverse. The
control and target must be distinct for reversibility.

### Two priority lists

Here is the part of the lower bound that does not
depend on how the four commands are implemented.
Give a permutation of all rosters two priority lists
of fixed masks. For every nonempty input X it may

- drop the top tier of X by the first list, or
- add everyone missing **except** the top tier of
  the missing by the second list.

In the first case the starting set must be nonempty.
The empty input may use another source, but its
output must also be possible by one of these rules.
A list gives site i the sequence of bits saying
whether i is selected. Lexicographically highest
wins, keeping **all ties**.

Pick a global winner d of the first list. It wins
in every subset containing it. Hence only the
second rule can output a group containing d.
Ask for every such output missing just j and k.
Both are winners on the same missing set. Thus
all sites other than d have identical second
priorities. This uses surjectivity in an essential
way.

There are two exceptional rows to charge, the
empty input and the preimage of U−{d}. Outside
them no site except d can be added. In fact
if a missing j joined there would still have to
be some missing winner, and if d alone won the
output would be the exceptional one. By the tie
all missing sites other than d win together.

Each bit gains as often as it loses. So outside
d, at most four rows change any **specified**
bit. If d ties with everyone else the same
argument applies to d. If d has a different
priority, staying zero at d outside the two
exceptions requires a deletion at some other
bit. Otherwise d would tie with some other
winner in the second list. Charge two rows to
each of the n−1 other bits and two to exceptions.
At most 2n zeros stay zero. Just as many ones
stay one. Each bit thus disagrees with a fixed
choice of sign on **at most 4n rows**. This
lemma allows even unrelated priority lists.

[Paths](../../Pinwheel/Collective/FlowTwoPaths.lean),
[priorities](../../Pinwheel/Collective/FlowPriorities.lean)
and [two orders](../../Pinwheel/Collective/FlowTwoOrders.lean)
give the argument. [Counts](../../Pinwheel/Collective/FlowRowCount.lean),
[deviations](../../Pinwheel/Collective/FlowDeviation.lean)
and [sign](../../Pinwheel/Collective/FlowSign.lean)
give the finite counting and composition laws.
Local `flow-proof-101..107`. It remains to link
the two lists to every possible program.

### Exponential separation

The link holds for arbitrary finite programs. Split at each
Retire. Just afterwards X = L, so these n bits must still
encode all 2ⁿ inputs if the final map is injective. Every
cut is a permutation. Before the next retirement, X can
only jump to full. If there is a Question, consider the
last one. It leaves L either empty or equal to X. If a
Wake has occurred, both empty and full have membership
U here. Any other roster lifted to U would force a
collision. With no Question, use the starting forms,
which already have L empty or equal to X.

On the free branch with a nonempty roster, each Protect
retains the speakers if there are any, and otherwise
everyone still free. No Wake in the suffix can intervene.
The next Retire drops exactly the highest priority tier
according to all these masks. On the blocked branch the
first Wake makes precisely the missing people free.
All old members are on B. The same rule now applies
to the missing people and the remaining masks. Without
a Wake the blocked branch keeps its original roster,
as with an empty list of priorities. This proves the
two-list premise above, including the source for the
possibly lifted empty input. See [survivors](../../Pinwheel/Collective/FlowSurvivors.lean)
and [last question](../../Pinwheel/Collective/FlowLastQuestion.lean).

The trailing segment without a Retire can only enlarge
membership, so on a permutation it is the identity.
[Across cuts](../../Pinwheel/Collective/FlowPhaseCost.lean)
the distances to fixed choices of sign add at most.
This follows by counting exceptions, pulling the second
exception set back along the first bijection. Compose
the signs by XOR. No independence assumption.

Thus for each bit of a reversible result there is a sign
with ≤ **4nR** disagreements from that signed input bit,
where R counts retirements. A conditional flip with a
distinct control disagrees with **either** sign on
exactly half the rows. [Four.separation](../../Pinwheel/Collective/FlowFlipGap.lean)
proves both bounds for the same `Moves` interface. The
lower bound even allows arbitrary final B holds if the
membership alone has to represent the permutation.

| Data bits n | Four commands, necessary Retires | One independent listener, total slots |
| ---: | ---: | ---: |
| 8 | 4 | 8 |
| 12 | 43 | 8 |
| 16 | 512 | 8 |
| 24 | 87,382 | 8 |
| 32 | 16,777,216 | 8 |

Lower bounds are rounded up from 2ⁿ/(8n). No claim of
tightness or that a gigantic word fits the hardware.
Both sides have n data sites **and only these sites**.
All bijections are available in both languages. A
purported simplification of the interface can still
cost exponentially much time. This is a separation
between two source grammars on the same model.
A controller that already knows j can simply send
it to i. The comparison concerns internal state
feeding another interaction at a fixed representation.

Local `flow-proof-108..111`. Import and axiom check at
111 includes `direct`, `paths_near`, `deviation`, `gap`
and `separation` with the standard three axioms.

## How sensitive is the gap to one extra site?

Hold the direct representation and all the bystanders
fixed. Allow one more voter h that starts absent and
must end absent. The proof just given breaks. The cut
register now need only be injective on **half** a cube.
Try to use that half explicitly.

A prospective construction uses registers a, b, h.
Each row below is a phase ending with Retire and
Question ∅. In the second phase select h present
and b absent, using Question b, Question h, Question U.
In the other phases test a or h individually with
a Question followed by Question U.

| Enabled when | Protect masks before Wake, in order | Protect mask after Wake |
| --- | --- | --- |
| a | {b}, {a} | U−{h} |
| h and not b | {h} | U−{h} |
| h | {h} | U−{a,b} |

Prediction is a ← equality of a and b, b ← not a,
h restored. Use a = control, b = target. Then move
the target to h, the control to target and h to
control, inverting on each move. A move with empty
destination t is the same phase with the source as
the condition and first protect mask, U−{t} after.
This would take 44 commands. Check for mistakes
and shorter words before accepting the price.

Within the comparison budget search short clean
phases on three bits. Include arbitrary other sites
by accounting for a present and a missing bystander
as two separate classes, including their possible
absence. Enumerate or record the exact library and
path metric. Compare on raw clocks and prove the
uniform result if a short construction survives.
This tests a change to the actual resource bound.
No new chip behavior is assumed.

### Planned reproducible checks

Run [the small searches](../../scripts/collective/four_search.py)
from the project root after the fleet.

```sh
PYTHONPATH=scripts python3.12 -B -m collective.four_search
python3.12 -B -m unittest test.test_collective_flow_four
```

For two sites enumerate all injective intermediate maps,
including mixed holds, by BFS. Compare forced expiry on
the chosen side, optional expiry, and Four. For each of
1..4 sites enumerate priority lists by the function
sending every subset to its top tier, then all distinct
assignments of the two allowed results on nonempty
rosters. Give the leftover output to empty if reachable
from any source.

For the spare-site search restrict phases to a prefix
of questions on the three distinguished sites or U,
then zero to two Protects selecting local subsets,
optionally Wake and one Protect excluding a local
subset, then Retire and Question ∅. Require an early
positive selection on the free branch, so present
bystanders are retained even if absent bystanders exist.
On the blocked branch, adding anything must be possible
even with no absent bystanders. Full-group questions
with no member may act on a fictitious flag. This makes
no difference since any input with no local members
must take the blocked branch. Quotient question prefixes
by truth tables. Use Dijkstra on ordered four-row codes
and count every closing question. Only this library is
being searched. Each search partition uses the earlier
limits. Check examples separately in the slot and raw
interpreters, and try a uniform Lean proof.

### Can we check all population sizes on a small roster?

A site that offers and listens exactly like another site
with the same input state might be replaceable by a
single representative. Try the law on **all** timed words
that satisfy `Realizes`. The copies can have different
incoming phases even when all are on the same hold.
Picking one copy per role is justified only if every
such choice predicts the same public words. Try proving
the public trace and both charges at each copy, keeping
the cost of wiring or servicing extra copies separate.
Use this on the spare-site problem. Realize every
distinguished role once and represent all other sites
by at most one present and one missing bystander.

### One representative per role

The law holds under precisely stated coverage and input
assumptions. A map from participants to roles must have
image **equal to the roster being simulated**. Each copy
receives its role's commands and initial three-state hold.
The endpoints may have **different** five-state phases
within that hold.

Suppose the small program has a `Realizes` report.
Consider its entire family of initial phase assignments.
Each copy agrees with some assignment at its label.
There is also one assignment selecting a representative
from every label. The public vote is constant across the
family. Any positive contribution from a copy therefore
implies a positive in that common vote. Conversely the
representative assignment witnesses every positive for
the expanded group. Since the next local step sees that
same vote, these correspondences remain true inductively.
This preserves both charges **at each copy**, the public
words and the final holds. The length stays unchanged.
Extra devices and concurrent host service still cost.
The proof uses universal agreement of the report,
including intermediate answers. Checking one choice
of phases does not give this guarantee.

[Replay](../../Pinwheel/Collective/FlowCopy.lean),
[population](../../Pinwheel/Collective/FlowPopulation.lean)
and [local check](../../Pinwheel/Collective/FlowAmbient.lean)
work even on timed schedules. For Four, write masks on
named roles and a single unnamed rest. The rest may
contain any mixture of people initially in and out.
Test both types of bystanders, either alone, and neither.
[Four.populations](../../Pinwheel/Collective/FlowFourRoles.lean)
makes these four checks sufficient at each input.
Only represented labels have to finish correctly.
No branching on the input is added to the code.

### One extra bit already breaks the bound

The first three phases above describe the right circuit.
The move order in the proposal was wrong. At control
and target both zero the proposed order leaves control
one and target zero, exactly reversed. Keep
[the counterexample and correction](../../Pinwheel/Collective/FlowSpareWord.lean).
After the equality circuit move **control to spare,
target to control, spare to target**. The target
receives the equality bit, hence flips exactly when
control is zero. Control receives two inversions of
its original bit. The extra voter starts and ends absent.

The [gate test](../../Pinwheel/Collective/FlowSpare.lean)
and [reuse result](../../Pinwheel/Collective/FlowHelp.lean)
give a 44-command implementation at every width with
one extra site, using the four commands alone. At 16 bits
this is already strictly faster than the lower bound
without the extra site. For gated circuits the bit
can be reused after each gate. Local `flow-proof-112..118`.
The finite kernel tests report only propositional
extensionality. The general proof uses only the three
standard axioms. `language-kernel-01` records the first
rejection. An attempted interpreted diagnostic of four
prefixes in 02 reached its 24 CPU second limit with
no output (exit 152). The corrected kernel decision
succeeded at 03 and is now in the tracked source.

### A 20-slot witness

The [phase search](../../scripts/collective/four_search.py)
at `a0cd59fd` visited 409 codes by its stopping point,
with 11,939 partial maps from 256 question functions.
It counted 348,185 table visits and outgoing map trials.
The shortest answer **in the restricted library** costs
20. The [kernel check](../../Pinwheel/Collective/FlowShortSpare.lean)
and reuse proof work at every width. Local
`language-search-02`, `flow-proof-119` and
`language-unit-08` (90 targeted tests, before adding
the short word to Python).

The same search log records the two-site BFS. Four
reaches all 24 permutations with 912 injective prefixes
and maximum shortest length 17, Core all 24 with 2,976
prefixes and maximum 7. With mandatory expiry on a
negative answer, even independent listeners gave
only two permutations with 906 prefixes. This last
obstruction is for two data sites with no spare.
The priority check at four sites saw 75 weak orders
and 358 feasible permutations in the relaxation.
The worst coordinate differed from its better sign
on eight inputs.

### From a person to a group

Try substituting a whole team S for a control in
both words. Do this **without consulting the input**.
Test all four possibilities for the membership bits
in S, including empty, and likewise for unrelated
sites. A mixed team is the dangerous case. Once
Wake fires, an absent voter may answer even when
somebody on the team was present at the start.
Keep a counterexample if this changes the gate.

The target is to flip one bit iff S is silent.
If it works, include all lower bits already updated
in S, beginning with the lowest bit. This should add
one modulo the counter size iff an external team was
silent, and leave all voters and the spare usable on
the next round. Compare reading each answer and
counting locally with counting on the wire and
using the result to drive another action. Check
the transition, the sum, role costs and raw semantics.
Keep the same search and replay limits.

### Two uses of the sixth slot

The eight-slot substitution fails. With t absent,
one team member present and another absent, Wake can
make the absent one a speaker. The answer adds t.
The 20-slot substitution passed the small nonempty
cases. For S empty it lost all bystanders when
everyone except the spare started present.
Local `language-team-02` after a bad field name in 01.

Try a different arrangement. Use Question(S ∪ t),
Question(U), Protect(S ∪ t), Protect(S), Wake.
If S is present only its present people are free.
Otherwise a present t is the only free speaker.
When neither was there, everybody missing has
awakened. In the first case keep S, in the second
remove t, in the third add just t. A kept late
vote S → (S ∪ t) before Retire and clear is wrong
on empty (03). Simultaneously retire S with an
early t → S vote. The early hit takes priority.
This passes 10,668 input and mask cases in 04
(2..7 sites, target fixed).

Challenge both times. Try completing the five-slot
prefix with Core on three roles, independently choosing
listeners within whole roles. Also synthesize prefixes
from scratch if useful. Use all four patterns of
bystanders and all three patterns of nonempty controls.
Quotient identical effects and stop each partition
before the same state, time and transition limits.
Keep search results distinct from proofs. If the
short word checks, try compiling counters through it.

### A simpler general rule

The partial search at 05 through 07 was instructive.
Two distinguished roles alone suggested a suffix
which would release protected bystanders too soon.
With both kinds of bystander, a six-slot completion
of the five-slot prefix was found, then a **five-slot
program from scratch**. It flips t iff S was absent
and works for empty S too. With three individual
sites even unrestricted Core took five (09).
At 08 the five slots worked at all widths 1..8
with t fixed, all inputs and all choices of S
excluding t. Total 43,690.

Try the following generalization in the ordered
language. Write + for union and − for difference.
Use a nonempty group D disjoint from S. Let P be
**any** subset, including empty. A and B are always
kept except for the explicit expiry or release.

    B    S+D   → U−(S+D)
    B    U−D   → U−S
    A    U     → D            expire A
    A    D     → U−P          release B

Predict that a live S keeps the entire roster.
Otherwise any live D makes D stand down. If neither
group is active, enlist P and keep everyone already
present. With D = P = {t} this is a four-slot
conditional flip. The final release is the ordinary
[fusion rule](../../Pinwheel/Collective/FlowFusion.lean).
Also try omitting the retirement when D ⊆ P. With
S = U−D the first slot should disappear, giving
a three-slot edit of just the empty row. Test costs,
necessary conditions, the slot-saving substitution
and the shortest lengths in the three-site problem
for Core and one-side votes with a quiet release.
Keep the search replayable with the same limits.

## A four-slot conditional write

It works. Let K be a fourth mask. In instruction 3
retire D−K instead of D. The set X after the four
slots is exactly

| First applicable case | Result |
| --- | --- |
| X meets S | X |
| X meets D | (X−D) ∪ (X ∩ D ∩ K ∩ P) |
| Otherwise | X ∪ P |

S and D must be disjoint, D nonempty. No restriction
on P or K. The first two votes [select](../../Pinwheel/Collective/FlowChoose.lean)
exactly the present members of S, falling back to
the present members of D. Everyone else present waits
on B. If a free member remains, A stays and the last
two votes [can only remove people](../../Pinwheel/Collective/FlowSettle.lean).
If nobody remains, all missing members awaken.
There is now a speaker in D. Missing people outside
P are put back on A. The last slot releases everyone
on B at the same time. All temporary state is gone.

[Fallback.moves](../../Pinwheel/Collective/FlowFallback.lean)
lifts this to any initial phases in the indicated
holds. The five-operation Core word has the same
final state even for arbitrary starting holds.
One fewer slot changes charges. For D = P = {i}
and K empty, i flips iff S has no members. **This
includes S empty**, a plain inversion. It needs
just one physical bit per data bit in the model.
At width 16 the corresponding one-control permutation
in Four alone needs at least 512 retirements. The
earlier eight-slot witness still isolates the change
to just one independently addressed listener.
Here we relax more masks and fuse the release.

Local `flow-proof-120..122` and `language-fallback-01`.
The latter checked 468,008 cases at 1..5 sites with
K empty or full. The Lean result covers all widths
and all K. No simulated pins or measured wall times
follow from these checks.

### Can an arbitrary edit cost constant time here too?

The [other compiler](collective-inplace.md) needs
four extra sites for constant time per edit. The
new conditional write can already do the central
step of that construction. Even the two forms
"flip on silence" and "set on silence" with one
target should suffice, by serializing the other
changes of coordinates. That would still take
order n slots per edit.

Try a stronger possibility first. Two rows a and b
partition all positions into **four** roles by
(aᵢ,bᵢ). By the population law, a whole-role word
need only account for mixed and uniform inputs in
each role. Can a whole group change from all zeros
to all ones and vice versa while all intermediate
rosters stay fixed? Test the one-role problem
exhaustively. Separate pure states from the mixed
case. Try adding one distinguished position or
other roles if necessary. A free speaker can see
absence after moving the roster onto B and
releasing A. This may circumvent an n-question
test for full membership. Try turning a successful
exchange into a bound at exactly n data sites.
Same budgets per partition, no hardware changes.

### A two-role program exists

A single repeated role can change from all present
to all missing or the reverse with mixed inputs fixed,
but the simultaneous exchange failed. With a single
extra **distinguished ordinary data bit**, all 48
permutations allowed by the two role types appeared.
With **two arbitrarily repeated** roles there was a
13-step exchange of empty and the first role, and
a 10-step exchange of empty and full. Both leave
all mixed inputs alone. The last trial stopped at
its transition cutoff with 79 of 96 permutations,
not at exhaustion. Local `language-roles-01..03`.
One group really must be nonempty in each role.

Try rederiving the witnesses by shortest-word BFS
in the two-role quotient, retaining the frontier
sizes and all words needed for the compiler.
Allow a quiet-side release on an A operation in
a separate partition. Ask what smaller grammar
can do this, with one mask per command. Try
the same selectable mask forms on both sides,
then ablate commands. Include the negative
controls of one role, loss of a release and
three-site toggle. Each partition ≤1.8M states,
<50M edge attempts, ≤20 CPU minutes, one
search at a time. Terminate at the witnesses
or the cutoff and distinguish the two. Aim for
kernel tests and a proof that the compilation
survives arbitrary multiplicities.

Swap empty with a and conjugate a single swap
or edit of the empty row by that program. Use
the same bound on edits per table and the same
initial encoding as before. Compare total slots
and TX cost with the n+4 compiler. A small
permutation program is the interesting case for
a pin demonstration. Dense tables still need
a lot of upload.

### Three commands to investigate

[Replay the search](../../scripts/collective/role_search.py).

```sh
PYTHONPATH=scripts python3.12 -B -m collective.role_search
```

The search alphabet called **Trio** is

* A(M) has everyone offer A to M, with A expiry.
* B(M) has everyone offer B to M, with B expiry.
* P(M) has M offer B to its complement. Keep B.

The other time is always kept. For each of two
roles, start the representatives both absent,
both present or one of each. Track the images of
all nine inputs under a common word. Two inputs
which must finish differently cannot coincide.
Mixed copies must stay distinguishable. Deduplicate
identical one-step maps over all ternary states,
then BFS the remaining transitions. In the log
the side is followed by keep (+) or expiry (−),
then speaker and listener masks in order. A final
! releases B during A.

| Desired edit | Trio | Core | Core with quiet release |
| --- | ---: | ---: | ---: |
| Exchange empty with one role | 17 | 13 | 12 |
| Exchange empty with full | 12 | 10 | 9 |
| Send empty to one role | 12 | | |
| Flip a bit on a missing second bit, with a third unused data bit | | 5 | 4 |

The first three rows have two repeated roles
and allow only whole-role masks. The last row
has three individually addressed data sites,
so these two entries are exact for that width
and direct representation. No lower bound for
arbitrary masks at larger widths is implied.

At 09 a byte-sized edge index failed on the
last search with 283 distinct maps. 10 uses
tuples and finishes all eight partitions.
Keep both logs and the design probes 04..08.
In 07 the proper exchange fed an empty first
role would send empty to full. A role with no
representatives changes the problem.

Now try to use those very words as a compiler.
Test minimality in the class of command types
with a **fixed active side and fixed renewal rule**,
covering every width without helper sites. Two types
may force expiry on both sides even when masks
are unrestricted. A width-two obstruction suffices.
Also test any shorter route offered by the
three-role cases and readout using just Trio.

## Three commands suffice at the right asymptotic cost

**Every n-bit transformation on exactly n data sites,
in ≤51·2ⁿ slots**, plus one load slot. No hidden
scratch voters. The [older direct table](collective-inplace.md)
uses n+4 sites and ≤45·2ⁿ slots. Both have the
right order of growth by the existing information
bound. The six-slot difference is for bounds on
an edit. It says little about a specific table.

[Role.certifies](../../Pinwheel/Collective/FlowRoleCheck.lean)
tests only the represented (role, initial bit) pairs,
even when the table edit is irreversible.
[Role.complete](../../Pinwheel/Collective/FlowTwoRoles.lean)
makes the nine-input test sufficient for two
arbitrarily large, **nonempty** groups. Membership
in the first group plays the role of the Boolean
true. Let D denote that group, E its complement.
The proof distinguishes the two initial bits within
each group. The instructions themselves see only
the group.

All three [words](../../Pinwheel/Collective/FlowTrio.lean)
share an eight-slot prefix with a useful interface.

    P(D) A(∅) P(E) B(E) B(D) P(D) B(D) B(U)

If the input was empty, everyone is now free.
Otherwise the original people all wait on B
and all missing people are still on A. This
[makes silence a branch condition](../../Pinwheel/Collective/FlowTrioStart.lean)
while retaining the roster. Append any of

| Change | Remaining instructions |
| --- | --- |
| Empty ↔ D | A(D) A(E) B(∅) P(E) B(E) A(∅) P(E) A(U) B(∅) |
| Empty ↔ U | A(U) B(∅) A(U) B(∅) |
| Only empty → D | P(E) A(∅) A(U) B(∅) |

The [four small kernel decisions and negative control](../../Pinwheel/Collective/FlowTrioCheck.lean)
use no axioms. The compiled state, public answers
and charges use the general population law. Whatever
the decision, the new roster is ready in canonical
form with all its zeros on A. No result is read,
translated or put back by the host.

[One edit](../../Pinwheel/Collective/FlowTrioEdit.lean)
swaps empty with the source, edits empty and
undoes the first swap. Take D equal to the
destination of a proper exchange or assignment.
For a full exchange, divide at the first site,
using just A(U) if there is no other site.
To send empty to full irreversibly just wake
with A(∅). Coincident empty points cost nothing.
The [table proof](../../Pinwheel/Collective/FlowTrioTable.lean)
uses exactly the earlier elimination theorem.
A(Xᶜ) is the load from a fresh bank. Its only
input-dependent choice at any site is that
person's own bit. For the zero-bit theorem the
only table is the identity. Hardware applications
need a nonempty bank.

Local `flow-proof-123..129`. Joint import and
axiom reports in 126 and 129 use at most the
three standard axioms. At this point the result
is mathematical. CPU implementation, receiver,
pin replay and physical conditions are separate.

### A two-site obstruction to fewer command types

The width-two permutation search found only identity
and exchange of empty with full in mandatory-expiry
Core. A pair of inputs may suffice. In
`language-small-01..03`, from empty and any
other input a pair of opposite singleton rosters
never emerged. The seven missing oriented pairs
out of 72 for one starting orientation suggest a
law. At a common hold time, one run holds just
the left site and the other just the right.

Try proving that an oriented pair like this at the end
had to exist at the start, possibly at the other
hold time. Use that a vote creating or retaining
these holds has an actual ready speaker in each
of the two runs. If expiry at A is unavailable,
empty cannot be changed. If expiry at B is unavailable,
a clean permutation never uses B. On two direct
bits any first nonidentity A-only command should
already destroy injectivity. Keep the claim about
fixed choice of time and renewal per opcode. Check
whether releasing the unused time or richer pulse
codes would fall outside that statement.

## An exact minimum in the single-vote model

Count a command type by the time it uses and
whether a missing vote at **that** time releases
its hold. The other hold always renews. Allow
arbitrary masks, even independent speaker and
listener masks. Require the ordinary enrollment
boundary before and after, at **every** width
with no helpers. **Three types are necessary
and sufficient.** The upper bound even uses
just one mask bit per site. A common instruction
with no site distinction could never break
symmetry starting from empty.

The proof uses just the two-site permutation
that flips the first site if the second is absent.

1. A expiry has to exist. The empty input changes.
2. B expiry has to exist. If missing, no clean
   permutation ever enters B, since it could
   never leave. Any first change on two sites
   would already merge inputs. The
   [local kernel test and induction](../../Pinwheel/Collective/FlowTrioLimits.lean)
   check one command on the four inputs. The
   conclusion holds for words of any length.
3. Some active vote must admit renewal on silence.
   Draw two rows for two runs. A crossing at A
   has just the second site on A in the first
   row and just the first site on A in the
   second row. At B reverse the orientation.
   With mandatory expiry, every crossing
   requires a prior crossing.

For the last claim, changing the other hold leaves
the crossing intact. At the crossing time itself,
each row must have had a ready speaker or the
hold would have vanished. If either desired hold
was there before, the other site on its row had
to be ready and avoided that hold, so cannot
be a listener. Thus its counterpart on the
other row already had the desired hold too.
If both desired holds are new, both sites listen.
The two sites escaping the common action must
already have been on the **other** hold,
giving precisely the reversed crossing there.
This argument uses two sites in an essential way.

Apply this to empty and the singleton containing
the second site. They do not cross. Their images
are exactly the opposite singleton rosters.
See the [crossing invariant](../../Pinwheel/Collective/FlowCrossed.lean)
and [minimum, including a witness](../../Pinwheel/Collective/FlowTrioMinimum.lean).
`flow-proof-130..132`, at most the three
standard axioms. This is a minimum number of
time and renewal combinations, **not** a bound on
ISA opcodes, post-scheduling releases, other
encodings or auxiliary memory.

### What if we relax the quiet side?

The premise about the unused hold is consequential.
Try two combinations where A always releases the
unused B. On a B vote the A marker is mandatory
for the single-step ordered model. Also allow
one globally silent command if necessary. Run
all two-site gates through independent masks,
then try to realize the short basis on entire
groups if two combinations still suffice.
If the pair fails, identify the obstruction.
Include possible absence of any vote in the
budget, using the same limits.

All 15 pairs of distinct ordered single-vote
types with optional B release failed the gate.
On a B vote we require A renewal. An instruction
with no speakers can always be expressed at A,
including release of both holds. At A, if B always
releases, the next state is canonical. On a miss
with both releases everybody becomes ready. The
empty input therefore forces **all** other rows
to produce a hit, since a second miss would merge
them. At most one site can be a listener, or two
singleton inputs would both go empty. Yet then
there is a row collision between full and the
set of nonlisteners, or between empty and full.
Test this argument even when B votes before the
release are unrestricted. Local `language-small-04`.

This stronger obstruction holds at every width ≥2.
[Both releases](../../Pinwheel/Collective/FlowDoubleRelease.lean)
can follow **any** input encoding that holds exactly
the original zero bits on A, even if a complex
calculation decides which ones wait on B. Injectivity
would require a listener hit on full, exactly one
listener and therefore the collision described above.
[The first early vote](../../Pinwheel/Collective/FlowTrioQuiet.lean)
of a reversible computation cannot take that form.

Allow a command at A to release the unused B.
Count each choice of active time and the two
renewal bits as a distinct type. A B vote in an
ordinary ordered step still requires the A marker.
[TrioExact](../../Pinwheel/Collective/FlowTrioExact.lean)
proves three still necessary. If every command
retains its unused hold, use the preceding result.
Otherwise there must be a B command (A alone
cannot perform this gate), an A command with A
expiry and an A command other than double release.
Given any A command that releases B, these force
at least two distinct A types. The upper bound
does not use the new option. `flow-proof-133..135`,
at most the three standard axioms.

The gate counts one broadcast per side actually
used. A simultaneous ballot, even one with only
two local choices, is a different question. Try
that question separately using masks with one bit
per site and no change to the ordered boundary.
Enumerate command pairs and the two-site permutations
first. Require at least one A expiry. A command
with votes at both times must renew A. If a pair
works, test the two-role exchanges. Use the same
search limits and report partial cases separately.

### A different answer with simultaneous votes?

At `0b4f221a` the small search (05..08) found
eight command pairs passing all two-site permutations.
None reached the repeated two-role exchange.
Several reached all three required exchanges when
the first role had a single member. The promising
pair keeps A(M) from Trio and uses this ballot.

* M offers late and listens at both times.
* Its complement offers early and listens late.
* Renew A, expire B. Early contact wins ties.

In the small tests the second command with mask ∅
restored all B holds to readiness. On D = {i} and
E everyone else, the same pair reached inversion
of i in five slots, exchange of empty and i in six
and irreversible assignment of empty to i in six.
These three operations alone would suffice for
arbitrary transformations, with a possible penalty
for moving between rows. Test whether a single
ordinary member of a larger D can instead act as
a pivot, leaving two arbitrary groups. Aim at
constant-cost exchanges as before. Check one
site and the complementary singleton corners.
Same limits. A two-command result here would
use **both** times simultaneously. Also ask
whether the single-mask restriction distinguishes
this pair from an alternative with two independent
masks.

The three-role trials (09,10) exhausted all
eight surviving pairs on the two specified swaps
(sole pivot plus one repeated group, or just that
group) with a second repeated group as bystanders.
No solution. With a single control and a single
target, the chosen pair's search for a conditional
flip in the presence of a repeated bystander group
reached 1,400,001 states at depth 17 without one
(11). This cutoff does not prove impossibility.
The corner checks on the three small words worked
even at one site (12). A flip when anyone else
is present took 11 in the six-case quotient (13).

### Plan a compiler with exactly those two commands

Translate by xoring a using the one-bit inversions.
For an edit of a and b the second point is now
d = a XOR b. Choose a pivot i in d and leave it
alone. At each other j in d use the 11-slot flip.
It keeps empty fixed, yet the live pivot makes it
erase j from d. Edit empty and i. Undo the list in
reverse order before undoing the translation.
Target ≤32n+6 slots per edit, with arbitrary
orientation and no scratch. Test the two-command
language in the same physical and software setup
as Trio. In parallel, in the mathematical sense,
compare one more local choice in the ballot.
If it gives the same two-role programs as Trio
cheaply, it would clarify which part of the
expressiveness is actually scarce.

### Exactly one offer time and one listening time

The third local choice does change the answer.
Probes 14..16. A slot always has a single
renewal time. When A expires have everyone
offer A. At each site choose to listen at
A or B. At B expiry let sites choose among

| Label | Offer | Listen |
| --- | --- | --- |
| 0 | A | B |
| 1 | B | A |
| 2 | B | B |

The A instruction is state-equivalent to the
existing A(M) because there is no vote at B.
One of these three late choices can also listen
at both times instead of just B in the words
found. Check both versions. Try representing
them and the two-choice candidate in a common
syntax. A command is a static whole-group choice
of which hold may expire, plus local choices.
Charge one slot for two simultaneous votes.
Do not confuse the number of global choices with
the number of local combinations. Recheck the
one-global-choice lower bound allowing arbitrary
local control in the ordered model. Compare the
binary and ternary local costs for the nine-case
two-role edit, and the table cost when roles are
free to proliferate. Test the schedule at the
slot, lowering and independent waveform levels.

### Reuse the compiler itself

The newly found words have precisely the three
specifications of the Trio programs, and the same
singleton and full exceptions. Extract one plan
parameterized by the three word generators and
the start instruction. Require their state and
length laws. Run it against **both** alphabets,
retaining the earlier checks and CLI access. A
third person should be able to try a new encoding
by filling in the same small interface, including
the proof of what happens on mixed groups.
Compare action tapes, private bit order and raw
replay after lowering. No changes to existing
competition images or other studies' protocols.

## Two global settings if we use both times

The [Duo words](../../Pinwheel/Collective/FlowDuoWords.lean)
meet the target. A slot has one global choice of time
at which silence matters. Each ready participant
offers once and listens once. The exact local choices
are in [the previous table](#exactly-one-offer-time-and-one-listening-time).
Write vᵢⱼ for a B-expiry ballot choosing i in D
and j in E. Each word begins with

    v12 v10 A(∅)

First everyone offers B. D stays ready, E waits.
If anybody in D was in, that person now offers B
while listening at A. Hence D stays ready and E
keeps waiting. If D was absent there are no offers
and E is released. Thus **only one of the groups
may speak**. The A instruction wakes every missing
site on silence. The only case where both groups
are now ready to speak was empty input.

| Result | Suffix |
| --- | --- |
| Empty ↔ D | v10 v22 A(∅) A(E) v10 v10 A(D) v01 v00 |
| Empty ↔ U | v01 v22 A(D) v11 A(U) v00 |
| Only empty → D | v01 v00 |

Try the last word by hand. On v01 the newly
filled roster is the only one that can disagree.
D offers early while listening late. E offers late
while listening early. Both offers land. D waits
on B and E retires on A. All other inputs still
have their initial membership. v00 can only offer
A and nobody listens at A. It releases every B,
returning to the common enrollment boundary.

[FlowDuo](../../Pinwheel/Collective/FlowDuo.lean)
also permits label 2 to listen twice. In these words
that label is only used when all offer B, so its
extra listener is unnecessary. Keep the variants
separate when accounting for private traffic.

### A shared compiler

[RowPlan](../../Pinwheel/Collective/FlowRowPlan.lean)
states the contract. Supply three programs as
functions of a role mask and the instruction
for a simple A mark. Prove validity and the five
state laws, including the singleton and full
exceptions. Supply a uniform bound p on all
three programs. [RowProof](../../Pinwheel/Collective/FlowRowProof.lean)
handles exceptional widths, conjugation and
elimination, with price at most 3p per input row.
Both [Trio](../../Pinwheel/Collective/FlowTrioEdit.lean)
and [Duo](../../Pinwheel/Collective/FlowDuoBook.lean)
now use this proof. The two-time ballot reduces
the bound to **36·2ⁿ** on n sites. No change to
the existing chip, the table, the data placement
or the electrical operation itself. It changes
what each participant can do during a slot.

`flow-proof-136..143`, joint report at 143,
at most the three standard axioms. These words
do not yet demonstrate physical speed or guarantee
that an installed program fits the chip.

### Can we fit a whole byte?

With two slots for setup and final observation,
the worst-case bound above is already too large
for the [8,190-slot split tape](collective-inplace.md#why-the-costs-are-different)
at n=8. Observe that the compiler spends one
exchange, an operation and another exchange
per edit. Can we walk from one edit into another,
using **empty itself as a buffer**? Try keeping a
list of destinations for the labels still occupied.
If empty is not a target, move its occupant to
the desired label, using an irreversible assignment
if the occupant there already wants that label.
If empty is unoccupied bring in any remaining
misplaced group. When empty is wanted and the
function is not onto, exchange its name with an
unwanted target, and correct it at the end. For
a permutation use cycles. Target ≤24·2ⁿ slots
and a genuine 8-bit replay. Same budgets.

### Spend the empty roster once

Yes for Duo. [Hub.plan](../../Pinwheel/Collective/FlowHubPlan.lean)
uses at most **2·2ⁿ** exchanges or assignments from
a single center. An exchange with itself costs nothing.
This is a compiler trick. No participant has to know
the current row, or tell a host to do something about it.

At compile time carry a map from present labels to
destinations, an unfinished list of noncentral labels and
one bit deciding whether a missing target can act as a
vacancy. At runtime there is just one actual label,
the current roster. Start an unfinished path by
exchanging its head with the center. Follow the displaced
labels to their destinations. In the permutation case
finish a cycle when the center is correct again. In
the vacancy case merge the center into a finished
destination to leave the center unoccupied. The
[step invariant](../../Pinwheel/Collective/FlowHubShift.lean)
proves transport of **every** possible occupant except
vacancies. A vacancy can even stand for an arbitrary
wrong destination without affecting that invariant.
The finite work budget charges two per unfinished
label plus one for a busy center in the vacancy case
or an idle center in the permutation case.

[Row.Correct.stream and Row.Bounded.stream](../../Pinwheel/Collective/FlowHubStream.lean)
reuse both libraries **unchanged**. This gives 24·2ⁿ
slots for Duo, at most 6,144 for a byte before load
and read, and 34·2ⁿ for Trio. See local
`build/collective/flow-proof-144..147`, including
`Hub.exact_plan` and `Hub.steps` with the three
standard axioms. These are bounds on actions, pending
emission, capacity accounting and installed replay.

Can we get **both** under the same tape limit? The
two-for-one price forgets that the second move can be
a cheaper merge and a noncentral cycle needs at least
two labels. Try charging for the work until a merge
or until a cycle closes. Target 29 and 18 slots per
row. Same proof and test budgets.

### Two prices are enough

Let an exchange cost at most p, a merge at most q
and choose q ≥ p/2. **The same walk costs at most
(p+q)·2ⁿ.** In the vacancy case reserve q when the
center is busy and nothing when it is free. One
unfinished label pays for its move and the change
of reserve. In the permutation case reserve p at
rest, q when one move away from closing a cycle
and nothing otherwise. Opening a new cycle from
rest cannot immediately put it one move from
closure, by injectivity. The inequality 2q ≥ p
pays for the last step. A disjoint transposition
indeed spends three exchanges for two labels.
This is an upper bound for this compiler, with
no claim about optimal words on the machine.

| Library | Exchange cap | Merge cap | q | Slots per row | 256 rows |
| --- | ---: | ---: | ---: | ---: | ---: |
| Trio | 17 | 12 | 12 | 29 | 7,424 |
| Duo, either listener rule | 12 | 5 | 6 | 18 | 4,608 |

See [Hub.cost](../../Pinwheel/Collective/FlowHubToll.lean)
and [Row.solo_stream and Row.ballot_stream](../../Pinwheel/Collective/FlowHubRate.lean),
`flow-proof-148..149`. The checked bound covers the
table body, independent of the starting phase. It
leaves room for one private load and three slots
per output question for a byte under either library.
Next test that the **same** alphabets can observe
a group, restore the roster and feed the next block,
and test the cost under actual lowering and replay.
Same budgets.

## A test inside a longer computation

Let S name any group. To ask whether any member of S
is present, Trio can use P(S), B(U), B(∅), metering B
in the first slot. Duo with single listeners needs just
**two** slots. Give S the late-to-late role and every
other site the early-to-late role. Meter B. Then have
everyone offer early and listen late. Silence at B
releases the temporary holds. With the double listener
allowed we can instead use three slots. Keep the common
Duo stem's first two ballots, meter B on the **second**
and finish with all early-to-late. This last read works
with either interpretation of the third local choice.

[Listen.observed](../../Pinwheel/Collective/FlowListenRole.lean)
checks all sixteen presence patterns of member and
nonmember in each role and transports the **vote** as
well as the pool. Even an empty S or empty complement
works. [Listen.Gives](../../Pinwheel/Collective/FlowListen.lean)
can prepend or append arbitrary compatible interactions.
Only prepending changes the meter index. A test can
therefore live well before the end of the tape. Its
result stays available via the final meter, and **all**
data remain available for computation immediately.
For one selected answer v in k slots the address is
k−1+v. The device theorem still requires the board,
quiet tail, meter and policy hypotheses. One meter
does not stream out a byte. With several sampled
questions its natural result is a count or a predicate
of the count. Local `flow-proof-150..151`, standard
axioms only.

Next implement both libraries and both compilers in
the shared scheduler, compare every two-bit map and
the byte endpoints, and check emission against Lean in
a separate batch. Retain each private site's single
choice even when the listening time is known silent.
Use the [language comparison contract](collective-language.md#comparison-contract).
Charge the private load and the selected observation,
as well as the blanks, readout and service at installation.

### What a byte actually cost in the first replay

Use [Rows](../../scripts/collective/flow_rows.py).
Its ordered dictionary follows Lean's low-bit-first
order without repeatedly scanning all labels. The
input bit number is still the mask index. The
[common scheduler](../../scripts/collective/flow.py)
now accepts **Quiet** for listeners at a statically
silent time. It preserves those listener bits on the
pins. An input Vote with value zero still cannot
establish a quiet seam.

[Tests](../../test/test_collective_flow_rows.py)
compare the two algorithms and three encodings on
all two-bit functions, every three-bit edit and
raw-clock replays with an observation followed by
a bitwise complement. Local `language-walk-02..04`
and `language-unit-09` (99 tests). A shell delimiter
error preceded the first small probe, with no run.
For the two large replays use n=8, x=110 decimal,
load, table, observe all eight singletons in order,
meter parity. Rows below show **two different
workloads**, chosen to stress the two prices.

| Price | Trio, constant 1 | Duo, x xor 1 |
| --- | ---: | ---: |
| Previous table compiler | 11,726 | 4,581 |
| Walking the center | 7,390 | 4,581 |
| With load and eight tests | 7,415 | 4,598 |
| Output, count, parity | 1, 1, 1 | 111, 6, 0 |
| Longest private TX | 59,333 | 36,797 |
| All TX bits | 630,405 | 390,960 |
| Requests incl. upload | 10,012 | 6,263 |
| Fast service clocks | 2,429,987 | 1,511,147 |
| Slow service clocks | 52,539 | 41,627 |
| Elapsed slow clocks | 209,483 | 130,607 |

Both have 30 devices, 60 words, 13 nets, 11 fast
and 19 slow service ports, 90 boot commands and
one RX bit. Costs here use the fixed installation
plan. The bus, private pulses, dates and RX result
were checked by the raw model. The full bank has
yet to run on these words. Both functions have
far cheaper structured implementations. Even among
literal table compilers there is no saving on the
second example. These are stress cases for the
compiler, poor reasons to use a physical network.

### Which costs are fundamental?

Try proving that two renewal settings really are
needed for valid ordered actions, even with arbitrary
masks. Then ask whether the exponential slot count
for unstructured functions is intrinsic to the
command model. Count all functions against all
padded fixed schedules, holding the input and output
conventions fixed. Do not assume that every structured
problem is expensive. Same proof and check budgets.

### A stronger falsification attempt

Allow even the exceptional late vote during early
expiry. Can **one fixed pair of renewal markers**
suffice? For two sites, from the representative
phases 0, 4 and 6, if the early marker is absent
no 5 can arise. Test all 144 possible pairs of
local choices for each late-marker setting.
At a last step with early expiry, to deliver both
early singletons and both sites early, we seem
to need **both late singletons just before it**.
Without either marker these seem unable to emerge.
Do not simply project away phase 5. The one-step
claim has a concrete counterexample there. Try
proving the statement for arbitrary word length
and every two-bit permutation.

Local exploratory probes `language-fixed-01..04`
include failed strengthenings. With variable late
marker, a search from the representative phases
finds 23 nonidentity permutations. This does not
check an arbitrary incoming phase. Keep separate
the questions of fixed markers, of one marker
that can change and of a conventional binary
choice between two settings. Same budgets.

## Exactly two renewal patterns, even with full timing

[Marker.same and Marker.needed](../../Pinwheel/Collective/FlowMarkerBound.lean)
settle the fixed-pattern question in the stronger
model. Use two direct bits and the same representation
at either end. Start even just from ready and phase 4.
No restriction on the duration, choice of masks, double
listeners or simultaneous votes. Every surjective
table with **one fixed pair of markers is the identity**.
Duo gives universality with two pairs for every width.
So the number of different public renewal settings
for a universal family is exactly two. This says
nothing yet about added sites, alternative encodings
or the least number of bits to send over a wire.

* With the early marker always on, no zero can
  become a one. A permutation must be the identity.
* With the early marker always off, look at the
  [last step](../../Pinwheel/Collective/FlowMarkerLast.lean).
  To produce two early holds someone must have
  offered and listened early. To also produce the
  pattern in which that site is free and the other
  early, the first needs shelter in a late hold that
  expires, and the other must **both** offer and
  listen early. Now use the opposite output too.
  The two opposite late singletons must both be
  possible just before the last step and neither
  marker is on.
* [Marker.pulls_back](../../Pinwheel/Collective/FlowMarker.lean)
  pulls these two patterns back all the way to the
  input. With both markers off a late hold needs
  a late vote. A site left free in the other run
  cannot be listening late. Therefore it must
  have already been late in the first run and
  its partner supplied the required vote. This
  argument needs the exclusion of phase 5. Indeed
  take (5, free) and (free, 5), have both offer
  late with no listeners and no markers. They now
  give opposite late singletons. That exact
  [counterexample](../../Pinwheel/Collective/FlowMarker.lean)
  is checked as `phase_five`. With no early marker,
  5 is unreachable from 0 and 4. The putative pair
  of late holds is then already impossible at entry.

Local `flow-proof-152..154` including `Marker.enough`,
standard axioms only. The phase counterexample itself
uses none. The distinction is between an identity
and an irreversible loss **inside** the device. A
host who kept a record of prior answers could still
distinguish inputs afterward.

## Are exponential schedules a failed compilation strategy?

For **unstructured** maps, the worst case really is
Θ(2ⁿ) slots. Fix the data sites, starting convention,
slot geometry and output convention. The schedule
depends on the desired function. Inputs may select
their own initial bits but cannot program the schedule.
No auxiliary sites, host feedback or decoding a
register from the meter.

There are 2^(n·2ⁿ) tables and at most (k+1)^t words
of length through t on k instructions, allowing an
unused position. Each word on canonical inputs
produces at most one such table. This even applies
when ordered steps are abandoned inside a block.
[Entropy.capacity](../../Pinwheel/Collective/FlowEntropy.lean)
uses the actual execution on raw phases for the
uniqueness argument. [The instruction counts](../../Pinwheel/Collective/FlowEntropySize.lean)
are k = 3·2ⁿ, 2ⁿ+3ⁿ or 4·12ⁿ respectively. The
last permits three offer options and four listening
options at each site, and two independent marker
bits globally.

| Fixed alphabet | Necessary worst-case slots | At n=8 | Sufficient at n=8 |
| --- | --- | ---: | ---: |
| Trio | n·2ⁿ/(n+2) | 214 | 7,424 |
| Duo with fixed listener rule | 2ⁿ/2 for n ≥ 2 | 161 | 4,608 |
| Any split action | 2ⁿ/4 for n ≥ 5 | 67 | 4,608 |

[EntropyBound](../../Pinwheel/Collective/FlowEntropyBound.lean)
checks the first two upper bounds, tighter integer
counts for the byte lower bounds, and a consequence.
Even allowing the whole 8,190-slot tape for the body,
there is **no** universal direct compiler for n ≥ 14
on either small alphabet, or n ≥ 15 on full split
actions. Where capacity ends between the upper
and lower results remains open. Devices, upload
geometry and programming assumptions matter here.
It is perfectly possible to compile a particular
large structured function in very few slots.
Local `flow-proof-155..157`, standard axioms only.

## Can one public bit and one private bit suffice?

Compare three different constraints on the same
direct representation.

1. Two command types and one binary site choice
   in each type. First finish the singleton approach.
   Seek both loading and nondestructive readout with
   those exact choices. With only uniform local choices
   all members move in lockstep from empty.
2. A binary site choice with **the same meaning**
   under both marker settings. The marker driver
   could then own the entire program of public choices.
   Try even unordered schedules. Start with two-site
   permutations from 0 and 4. Check any positive
   result at arbitrary phases for a composable gate.
3. More local choices. Can they buy short operations
   on arbitrary-sized groups? Reproduce the earlier
   searches as a checked, bounded runner.

Use the same budgets per partition, separate full
closures from cutoffs, and retain misses. Count site
choices independently of the actual length of TX.
The current machine still sends the encoded bits
on the ordinary schedule.

### The fixed local code

Probes `language-codes-01..05`. Among 396
choices of two distinct local roles and two marker
patterns, only two pass all 24 two-site permutations
from the representative phases. Each chooses A or B
to offer **and listens to its own offer time**. The
second variant also listens to B while offering A.
The global bit says which moment gets a renewal.
Simple words reach a one-bit flip even with a
repeated bystander group. A word reaching a specific
three-bit exchange **fails** on adding another copy
of a bystander with a different bit. Preserve this
distinction. The two three-site ordered searches
cut off near 700k states, which gives no exclusion.

To decide whether this is a real limitation, quotient
out the order of the current distinct images of the
inputs. A collision kills an invertible prefix. An
edge between sets transports the order. Any program
returning all bits clean can be extended to a loop at
the starting set with zero represented by 5. Have all
offer B, then all offer A, renewing only A each time.
The first step puts active sites on B and aligns old
A holds to 5. The second releases B. Try to classify
the permutations on return. If the transported labels
of a set differ by an odd permutation on two paths,
and that set can return, some loop is odd. Otherwise
all returning permutations are even. Compare 2,
3 and 4 distinct sites with both local rules. Use
one pass through each finite graph, ≤1.75M states,
49M transitions and 20 CPU minutes per case.

Initial checks `language-codes-06..08` count
1,011,170 reachable sets on four distinct sites for
the first variant, only 808 if one pair always has
the same role. That pair is required to return
mixed on mixed inputs. Preserve full tables and
separate any search on repeated sites from an
unconstrained exclusion.

### A useful failure of the parity hypothesis

Both four-site systems have odd return paths.
`language-codes-09..11` finished the reachable image
graphs with 32,357,440 and 32,347,392 transitions.
Both have 112,263 images that can get back to the start.
A three-state simplification for the double listener
gave shorter witnesses (12..14). At four sites one
particular exchange took 29 slots. The probes 15..17
extrapolate the pattern through ten sites. It needed
a distinct spare **role** and the first variant did
the wrong thing at two sites. No extra physical
participant could be assumed.

Here is a simpler construction to prove (18..20).
Every site makes **one binary choice**, independent
of the public renewal bit. Early means offer and
listen early. Late means offer and listen late.
Those are the only two local words. A(M) renews
A and puts sites in M on the late setting. B(M)
renews B and uses the **same** local settings.
The votes themselves still renew either time.

Use the right to speak for ordinary registers.
Internally put X on late hold. Let all other sites
be either on early hold (flag zero) or ready
(flag one). The two representations coincide at U.
Try these laws on the internal representation.

* B(∅) complements the flag. A(∅) returns X to
  the ordinary register. A(U) does the reverse
  with flag zero.
* B(∅) A(i) A(U) B(U−i) adds xᵢ to the flag by OR.
  The last mask can be reduced to prune data on
  the branch with flag and xᵢ both false.
* A(i) B(U−i) flips i and sets the flag to its new
  value when either the incoming flag or xᵢ is true.
  On **empty with flag zero**, it just sets the flag.
  Do not assume this rule for general inputs with
  both flag and xᵢ false.
* OR every bit other than i into the flag, then use
  this flip. On an input with any such bit, repeat
  twice to undo it. On the other inputs the internal
  map has the cycle (∅,0) → (∅,1) → (i,1) → (∅,0),
  with (i,0) joining at (∅,0). Start with flag zero
  and do the **same** block twice to exchange ∅ and
  i. To merge ∅ into i, do it once and then flip i
  unconditionally in the register. No exception for
  one site. Aim for 8n−2 and 4n+5 respectively.
* Try the 13-slot controlled flip from 18..19 to
  change coordinates. Use it and the center walk
  to compile a table. Include a nondestructive
  readout and the private load. These actions can
  have B offers during A expiry. Prove the ordering
  condition **where executed**, on each admissible
  incoming state, and test an example where it fails.

This could be a much smaller physical programming
interface than the earlier pair with a private bit
whose meaning depends on the command. Prioritize
this fixed pair. Same proof and replay budgets.

### The internal flag works

[Binary.emit](../../Pinwheel/Collective/FlowBinary.lean)
uses the local bit for **both** the offer and the
listener. The public bit selects exactly one marker.
From [the step equations](../../Pinwheel/Collective/FlowBinaryStep.lean)
call the internal state P(X,b). All sites in X are
held late. Each site outside X is held early if b=0
or ready if b=1. Write R(X) for the usual enrollment.
The following laws are uniform in the hidden phases.

| Operation | Input | Output |
| --- | --- | --- |
| A(M) | R(X) | P(X ∩ M, 0) |
| A(M) | P(X, 0) | R(X) |
| A(M) | P(X, 1) | R(X) if M ⊆ X, else P(X ∪ M, 0) |
| B(M) | P(X, 0) | P(X, 1) |
| B(M) | R(X) with X ∖ M nonempty | P(X ∩ M, 0) |
| B(∅) | P(X, b) | P(X, ¬b) |

The condition on the fifth row guarantees the
early vote exactly where the proof needs it.
[Binary.trim](../../Pinwheel/Collective/FlowBinarySweep.lean)
takes A(i) A(U) B(M) with i outside M. It sets
the flag if it was clear or i was present. Otherwise
it clears the flag and intersects X with M. Prepend
B(∅) to cancel the negation, set M = U−i, and the
result is precisely OR of the old flag with xᵢ,
leaving X untouched. A sweep can include repeated
indices or none at all. It uses four slots per index.
Private loading from all ready takes A(X) A(∅).
Local `flow-proof-158..160`, standard axioms only.

### Why squaring a block exchanges two points

[Binary.flip](../../Pinwheel/Collective/FlowBinaryFlip.lean)
is A(i) B(U−i). When the flag or bit i is set, the
first slot either returns the ordinary roster containing
i, or adds i on late hold. The second slot therefore
either deletes i by an early vote, or opens the flag.
On empty with flag clear, opening the flag is the
only effect. Starting the flip with flag set always
works, so a clean NOT costs five slots.

[Binary.half](../../Pinwheel/Collective/FlowBinaryHalf.lean)
sweeps the other bits then flips. Thus **the only
exception** to toggling i and recording its new value
is (∅,0). Every other roster except the singleton i
still has some other active bit if it had one before.
On those inputs two halves undo each other on the
data, no matter where the flag ends. On the small
cycle the result differs.

| Entry with flag clear | After one half | After two |
| --- | --- | --- |
| ∅ | (∅,1) | (i,1) |
| i | (∅,0) | (∅,1) |
| Other X | (X XOR i, ¬xᵢ) | (X, xᵢ) |

This explains both the exchange and the assignment.
**The order of the internal cycle differs from the
order on ordinary data.** One implementation uses
the very same half twice. The other returns to the
ordinary register after one half and adds NOT.
`Binary.swap`, `merge` and `prices` prove the two
operations for all group sizes with a target site,
including one, at exactly 8n−2 and 4n+5 slots.
Local `flow-proof-161..162`, standard axioms only.
The temporary flag at U is observationally redundant,
as the representation law requires.

### Changing coordinates with two writes

The controlled flip has a useful explanation too.
To flip i when j is present, first flip i regardless,
leaving the **new** value in the flag. Do the same
trim twice, testing j and removing i and j on failure.
With j present both pass. With j absent exactly one
fails and i ends clear. Which trim failed survives in
the flag. Complement it. Now B(i) opens a shut flag.
On an open flag, j is absent and offers early, so
B(i) adds i. Thus the only conditional addition is
to the case where it restores the **original** one.
Close with A(∅). All bystanders keep their bits.

[Binary.controlled_ok](../../Pinwheel/Collective/FlowBinaryControl.lean)
checks that 13-slot word. To exchange empty and D
choose i in D, use i to flip every other bit of D,
exchange empty and i and do the flips again. This
[change of coordinates](../../Pinwheel/Collective/FlowBinaryBasis.lean)
is its own inverse. It works equally well for a
merge. [Binary.center_ok](../../Pinwheel/Collective/FlowBinaryEdit.lean)
gives precisely the same interface as the two-role
libraries, with prices 34n−28 and 30n−21 at n ≥ 1.
Local `flow-proof-163..165`. Now share the **entire
walk** including the price argument, and use one
packet comparison across all three libraries.

### One compiler and two obligations

[Hub.compile](../../Pinwheel/Collective/FlowHubCompile.lean)
accepts a block emitter. Prove its effect on every
register and its two prices. The walk then gives both
the effect and a slot bound for every function on
registers. No need to prove a new table construction
when the block uses a different internal representation.
Both earlier alphabets now use this contract too.

[Binary.universal](../../Pinwheel/Collective/FlowBinaryTable.lean)
gives at most (64n−49)·2ⁿ slots for n positive,
no helpers, n local bits plus one marker bit per
slot. No claim this upper bound is tight. In particular
it guarantees four arbitrary bits under the split
8190-slot body limit. At five it gives 8672 slots.
Loading and observation are extra. Local `flow-proof-166..169`, standard axioms.
Check the cost of a variable-length binary description,
the necessity of individual addressing and a separate
readout next. Also test whether marker programming
can be eliminated by repeating **one** fixed rhythm.
Allow the same finite-search budget as for the
image graphs above. Require a proof for all widths
before claiming scalability.

## Can the marker run on a fixed clock?

Take the same two local settings at all sites at
all widths and times. Each site can independently
choose either setting per slot. No auxiliary sites
or remapping of the register at entry or exit.
Consider a public signal that just repeats a word,
with **no** dependence on site count or the program.
Permit any finite prefix including partial periods.
Use any of the four marker pairs. The question is
whether *every* table at *every* width is possible.

### A lower bound from small machines

The [period search](../../scripts/collective/period_search.py)
excludes periods 1 through 4. Finite Python result.
No cutoff, no imposed upper bound on the duration,
no restriction to the ordered contact rule.

```sh
PYTHONPATH=scripts python3.12 -B -m collective.period_search
python3.12 -B -m unittest test.test_collective_period
```

1. A setting chooses silence, A or B as its offer
   and either, both or neither as listeners. Start
   with all 66 unordered pairs of different settings.
   Use two sites at phases 0 and 4. For every prefix
   keep the images of **all four inputs**. On an
   exact collision discard this branch. Recognize
   clean outputs at both 4 and 5. Merge only 6 with
   7, justified by [Flow.after](../../Pinwheel/Collective/FlowMemory.lean).
   The implementation scans contacts 4 through 7.
   The test checks all 320 transitions against the
   separate phase model including both late phases.
2. Even allowing arbitrary sequences of all four
   markers only four dictionaries realize every
   permutation on the two-site test. A offers and
   hears A, optionally also B. B offers B and
   either hears B or hears nothing. With just two
   marker settings only the B-hearing versions
   and markers A,B pass. The earlier count of two
   dictionaries from `language-codes-01` is reproduced.
3. Try all 316 primitive words up to length four,
   keeping rotations because the starting phase
   matters. Include clock position in the search
   state. The 32 surviving combinations all use
   markers A,B and B-hearing. For each take a
   four-site register using phases 0 and **5**.
   Track the image of the full register and the
   set of all 16 images. Sorting that set is exact
   since a common continuation acts on each image
   independently. At a clean permutation the image
   of full has at least three members. In particular,
   no complement. One counterexample at one allowed
   set of starting phases suffices.

Local `language-clock-13..14`, 1,758 closures,
314,174 states and 2,857,128 transitions in total.
This count includes the two-marker diagnostic.
This does not bound programmable prefixes before a
clock starts, extra sites or a different local
dictionary for each width.

### Where to try for equality

Probes 01..06 suggested ABAAA and ABAABBA from
loops at one exact representative. Probe 07 allows
other final phases. The shorter **ABBBA** looks
promising. Probe 08 exercises exchanges, assignments,
negation and negative controls across widths 2..9.
09..10 track the full input. 11 had a short lookup
table for two sites, corrected in 12 before the
independent first-contact replay above.

Cut the five-slot word between its two As. Internally
it reads A A B B B. That is a three-slot trim followed
by two B slots. These may be neutral or add a bit when
the flag is true or false. Two ordinary trims k then j
send b to (b AND NOT xₖ) OR xⱼ. Thus on rows missing
j they test absence, on rows containing j the flag is
set. To exchange ∅ with i try the following.

* Set the flag to xᵢ. Use those paired trims on
  all remaining bits other than j. Trim j and erase
  i on failure. Now only the old singleton has lost
  a bit and only that row has the flag clear.
* Repeat the paired test with guard i, on all
  other bits. Add i when the flag is set. This
  newly writes i only at the original empty row.
  Omit the first pass to merge the two rows.

Prove the result for every allowed entry phase.
Check one bit separately, and insist that loading,
identity padding and observation use the very same
rhythm. Measure cost including the expanding local
tapes. A regular clock still costs a TX stream on
the existing device.

### Five slots are a small instruction with two writes

Here is a useful authoring level. A register X and
one Boolean b can run the following instruction.
Choose a site i and two updates. Each update retains
the sites in one mask and adds the sites in another.

```text
q := (not b) or x[i]        # no index means true
X := (X intersect keep[q]) union add[q]
b := q
```

[Periodic.change and Periodic.compile](../../Pinwheel/Collective/FlowPeriodic.lean)
are the semantics and proof for lists of these
instructions. Data in the register have no reserved
coordinate. At X = U both values of b represent
the same physical state. This works because the
next test always passes on U.

Start with A(U) B(∅) B(∅) B(∅) to enter P(X,1).
From all ready use A(X) instead of A(U) to load
private inputs. For each instruction use exactly

```text
A({i})  A(keep[1])  B(keep[0] − {i})  B(add[1])  B(add[0])
```

The first mask is empty with no index. A pass
releases the register, intersects with keep[1]
and sets the flag. A failure temporarily adds i,
releases, then uses i to guarantee an early vote
on the third slot. It retains keep[0] and clears
the flag. Of the remaining two slots exactly the
one starting with flag one adds its mask. This
also works if no site can vote early. **There
is then no early hold in P(X,1)**. We can remove
an unnecessary guard from the earlier binary
control proof too. See [happens_where](../../Pinwheel/Collective/FlowBinary.lean).

Close with A(∅). Thus k instructions use exactly
5(k+1) slots of (ABBBA) repeated k+1 times,
including entry and return. Loading can be folded
into entry. No instructions is an identity frame.
Local `flow-proof-170..174`, standard axioms.

### Two votes can choose the entire write

[Periodic.guard](../../Pinwheel/Collective/FlowPeriodicGroup.lean)
generalizes a single test to a nonempty list S.
Choose its head j. For each remaining k test k
then j without writing. The flag becomes
(b AND NOT xₖ) OR xⱼ. End with the ordinary
instruction at j, with the two writes. Its selector
is now **NOT b OR any(S)**. Price 2|S|−1 instructions.

Take any two nonempty groups S and T. Let F be
four arbitrary masks indexed by two bits. Let M
be the sites to overwrite. Start with the flag set.

1. Test S. The flag is now a = any(S). Write
   F(a,1) to M. This is the provisional outcome.
2. Test T twice. Each time write only on failure.
   If T is present, both tests pass. If absent,
   the flag flips twice and exactly one fails.
   The first fails for a = 1, the second for a = 0.
   Give them F(1,0) and F(0,0), respectively.

The result on M is precisely F(a,t), with the
others unchanged. Here **t is the answer on the
provisional roster**. If M avoids T, t = any(T)
on the original data. Overlap with S is fine.
The final flag is a OR t. `feedback` proves the
general case. `alias` checks what fails if this
distinction is dropped. On two empty sites use the
second site for T and M and copy t to it. The
provisional one makes the final one inevitable.
A programmer expecting to copy the original bit
would get the wrong result.

[Periodic.gate](../../Pinwheel/Collective/FlowPeriodicGate.lean)
specializes S = M = {i}. It assigns **any** Boolean
function of bit i and the OR of the other selected
sites. With a single other site it costs 20 slots
including entry and exit. In general the lookup
costs 5(2|S|+4|T|−2) slots. An empty second group
in the one-bit gate takes just ten. To exchange ∅
and i, toggle i exactly when all other bits are
absent. To merge instead, set it on that condition.
`edge` checks both cases including n=1. These are
the same edits as in the programmable binary
library. Local `flow-proof-175..176`, standard
axioms, none for the aliasing counterexample.

### Five is enough, even with fixed duration

[Periodic.only_local](../../Pinwheel/Collective/FlowPeriodicTable.lean)
proves the converse. Choose any width n. Before
seeing the function, fix the number of repetitions
of ABBBA. The entire program for an arbitrary
function is now **a list of subsets**, exactly one
bit per site per slot. Pair that list with the marker
by position. For *every* input X the result is
R(f(X)). The guarantee includes the public answers
and both counts for every concrete entry phase via
`Does`. It requires no intermediate host service
to interpret the answers. It allows input-dependent
votes and charges. Neither the clock nor its driver
supplies a different program for different functions.

The proof uses the same [coordinate change](../../Pinwheel/Collective/FlowBinaryBasis.lean),
[route](../../Pinwheel/Collective/FlowBinaryEdit.lean)
and hub walk as Binary. A 20-slot controlled flip
introduces or removes one coordinate of the nonzero
endpoint. For n ≥ 2, either edit at a destination of
weight d > 0 costs 20(n−1)+40(d−1) slots.
At zero neither needs work. At n = 1 either edit
at the singleton costs ten. Thus 120(n−1)·2ⁿ slots
suffice at n ≥ 2. The uniform bound gives 5,760 at
four and 15,360 at five. A shorter individual program
can stop on a boundary or [pad with identities](../../Pinwheel/Collective/FlowPeriodicClock.lean).
This proof has no limit on n or streaming capacity.
These are active slots, excluding the separate
private load, observation and transport overhead.
The actual device has a finite tape, multiple engines
per site and a public TX driver even in this case.

Local `flow-proof-177..180`, standard axioms only.
The lower bound on period uses the separate finite
closures above. Next compare schedules across
implementations. Hold the table and input fixed
for equivalence, then hold the clock, positions
of the sampled vote, length and layout fixed
while changing the table. Check the logical
results, little-endian encoding, full tapes and
the raw sampled behavior. Keep the previous
limits per partition. Include the timing hazard
of using an arbitrary B command on a register
with unresolved early phases.

### See a decision without stopping

[Periodic.mark](../../Pinwheel/Collective/FlowPeriodicRead.lean)
exports the selector of instruction k (zero based)
from the **late vote in slot 4+5k**. The vote
is active low. This works inside a longer program,
including when both following writes are useful.
A register-only group test uses no writes, samples
the last test of the branch and restores all sites.
For k > 0 participants in the query use 10k slots
and select slot 10k−6. The policy ends in `10`,
all earlier bits zero. The end-of-slot count of a
positive answer is one below the tape length.
[Listen.Gives.low](../../Pinwheel/Collective/FlowListen.lean)
checks this convention against the policy and
marker sample, including the unused policy cells.

[Periodic.device](../../Pinwheel/Collective/FlowPeriodicDevice.lean)
combines one private frame, a padded table and
a nondestructive one-bit read. At width four it
uses exactly 5,775 slots and samples vote 5,769.
Function, private input and read index can *all*
vary on the local tapes. The theorem concerns
the selected RX bit under `Listen.Read`, including
its timing and streaming premises. The proof
does not establish them on a board.
Local `flow-proof-181..184a`, standard axioms only.
184a includes the exact earlier zeros in the
active-low policy required by the split emitter.

The [Python authoring interface](../../scripts/collective/flow_binary.py)
uses `Write`, `Instruction`, `branch` and `lookup`. Use
`compile` for a stream with a shared flag. Use `+` on
complete programs to start again with flag true.
Local `language-clock-15` ran the complement map for
all inputs at widths one through four, both marker
modes, through the raw wire model. At four, 1,240
and 2,215 slots including load and observation, using
the actual walk without worst-case padding.
`language-clock-16` passed ten focused tests,
`language-unit-10` all 111 in the combined selection.

For the next check compare the complete emitted private
and public bit strings against the Lean definitions,
including release, selection and policy. Reuse existing
matched limits with up to 2,000 compilations per batch.
Exercise contrasting table implementations including
extra sites and direct readout. Keep the raw-clock
checks separate. Bit string equality on selected
programs cannot establish compiler correctness for
arbitrary input or the timing assumptions of a wire.

### Bits on the transmitter

[Packet](../../Pinwheel/Collective/FlowPacket.lean) indexes the
five types of digital stream in the ordinary split lowering.
`stream_bit` reads the j-th TX cell of slot k, for j < 6.
Private release is the complement of `pull` at tick 2j.
The delayed renewal driver sends the complement of
`marker` at 2j+1. Enable and meter use the even ticks.
The policy is indexed by the final count.
For N active slots the lengths including blank and drain
are 8N+13 per local site, 8N+12 renewal, 6N+6 enable,
6N+7 meter and N+1 policy. Installation has other costs.

For either binary compiler, `packed` proves the entire
private TX is obtained by mapping 0 to `100111` and 1
to `011011`, then `001111` and 2N+7 releases.
`fixed_renewal` also removes all program data from the
delayed TX for the fixed-duration compiler.
These results constrain a prospective serializer. They
do not add one to the chip. Local `flow-proof-185`
built and checked the declarations with standard axioms.

Local `language-tapes-01..03` reached complete stream
agreement on the first five modes at widths one and
two (1,300 requests, 119,221 slots, 5,854,559 TX
cells in 03). In 04 some Duo programs of fifty
slots took seconds to emit, while longer fixed-clock
ones took hundredths. The initial probe had no
per-case timing. Logging added to the Python driver
during the first already-loaded comparison applies
to later processes. Measure the cost of using values
instead of functions for compile-time labels. A new
path must first agree with the definition and then
pass the same comparison, under the same limits.

[Relabel](../../Pinwheel/Collective/FlowRelabel.lean)
and [Labels](../../Pinwheel/Collective/FlowLabels.lean)
allow running both algorithms on concrete bit vectors.
An injection e and the law h(e x) = e(f x) suffice.
Elimination has the same edits in order. For the
central walk the missing label, branches, trace and
last exchange all transport. Store the second fixed
point of a merge once. The cached step is definitionally
equal to the original. After decoding, `edits_eq` and
`compile_eq` give literal list equality, including
every lowerer's choice of commands. Local builds
`flow-proof-186..187`, standard axioms only.

`language-tapes-04` finished all five remaining modes
(1,300 requests, 217,966 slots, 8,128,450 cells).
Together 03 and 04 cover all 4 one-bit and 256 two-bit
maps in each of ten modes. The selected input, index and
slice width rotate across the maps. This comparison
checks the full resulting register, selected vote and
all logical split TX strings, with no simulator in those
two batches. Only the 20-case smoke comparison in 02
also checked raw clocks. The functional-label driver
below is the reference for checking the vector version.

- [Lean emitter](../../scripts/CollectiveFlow.lean)
- [Cross-check](../../scripts/collective/flow_replay.py)
- [Mutation controls](../../test/test_collective_flow_replay.py)

### Full split comparison

`language-tapes-05` stopped at the 20 CPU minute limit,
exactly 20 minutes after launch by the log times. The
reference driver received EOF at request 5 (index 4).
Three-bit complement, input 1, bit 0, Trio. No TX
comparison was possible there. Earlier requests had
returned. Keep the failed log. Drivers in
[5c02f2f8](../../scripts/CollectiveFlow.lean) were
still untracked when these batches started.

06 repeated that input across all ten modes with
the vector planner, including raw clocks. All ten
finished. 07 and 08 reproduced the full request and
response digests of 03 and 04. On this host log times
for the two earlier batches were about 341 and 398 s,
then shell times 5.487 and 6.458 s. Startup and Python
checks included. These are offline runs with one thread
for Lean. The two changes to storage and merge evaluation
were tested together. No execution speedup on the chip.

From the root, use one batch at a time. The driver
builds its Lean imports with the local toolchain.

```sh
PYTHONPATH=scripts python3.12 -B -m collective.flow_replay first
PYTHONPATH=scripts python3.12 -B -m collective.flow_replay second
PYTHONPATH=scripts python3.12 -B -m collective.flow_replay varied
PYTHONPATH=scripts python3.12 -B -m collective.flow_replay raw
PYTHONPATH=scripts python3.12 -B -m collective.flow_replay byte
python3.12 -B -m unittest test.test_collective_flow_replay
```

| Local language-tapes | Batch | Cases | Slots | TX cells compared | Additional raw clocks |
| --- | --- | ---: | ---: | ---: | ---: |
| 07 | first | 1,300 | 119,221 | 5,854,559 | — |
| 08 | second | 1,300 | 217,966 | 8,128,450 | — |
| 09 | varied | 400 | 352,957 | 18,807,941 | — |
| 10 | raw | 80 | 35,243 | 1,835,086 | 989,684 |
| 11 | byte | 2 | 11,978 | 1,018,390 | 335,456 |
| Total | | 3,082 | 737,365 | 35,644,426 | 1,325,140 |

Cases can overlap. The fixed mode checks identical
shared streams within each batch and width. 09 uses
two deterministic tables plus eighteen seeded examples
at each of n=3,4. 10 uses the deterministic pair at
one through four. 11 uses the two earlier byte stress
functions with one read each. 12 passed three controls
including swapped sites, tail mutations and a wrong
register with the right answer bit. Use `--functional`
for the earlier planner on small cases. A premature EOF
now reports a subprocess status. No external waveform
decoder or simulated chip participates in these batches.
