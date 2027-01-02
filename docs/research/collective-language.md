# What can a reply do before anyone reads it?

**Consolidation decision, 2027-01-01 at `49d76f16`.**
Keep the [history](collective-review.md), the competition
entry and the earlier checks intact. Finish the
[panel replay](collective-checkpoints.md) in progress.
Close the [address bound](collective-volunteers.md)
here. Concentrate on a small programming interface that
can replace existing code, carry a computation across
a seam and suggest a new one.

## First hypothesis

A live participant may offer a pulse. Simultaneous pulls
on the same line form a union of occupied times. A second
guard takes the first available contact. Its own pulse
can keep it silent through the next opportunity to speak.
The crucial question at a boundary is **which histories
can any continuation tell apart?**

Try three descriptions of the same hardware.

1. Determine the next available time by the first
   contact, with the previous low included. Try the
   [overlapping](collective-admissions.md) and
   [separated](collective-reciprocity.md) pulses.
2. Retain only a set of available people. Where this
   fails, remember which of two times is holding each
   person. Check that too. Prove when the detail can
   be discarded, including when releasing a hold.
   Preserve both charges, public answers and latency.
3. Give an author just a vote that makes some listeners
   wait, and a way of ending a wait. Derive larger
   commands. State exactly which outputs can control
   the next command, which are observations at the end
   and when a purported composition has to be refused.

Price the published program before running it. Reuse the
current packet compilers. Seek exact correspondences
with at least two previously different studies. Prefer
adoption by their existing callers and identical traces
where appropriate. Keep the cost of the fixed schedule
separate from the cost of an input edit.

## Two tests for the same interface

* Can participants bid independently for several roles,
  reserve a full team or release everyone if a role
  is missing, and bid again immediately? Include the
  individual assignment dates and the case where a
  unilateral award leaves the next team short. Try
  to account for every temporary participant.
* Can each bit of a register be represented directly
  by the right to speak again? Try compiling any
  table on n bits. Accumulate results in temporary
  holds, release the old register, write and reuse
  the workspace. Compare forgetting both times at
  once, preserving one forever and releasing either
  separately. Can splitting the address reduce the
  number of devices without expanding time too far?

The two tests have to use a shared language and a
common route to the pins. Neither goal calls for
changing a device. A theoretical change must buy
something that the existing timing rules cannot
already do at the stated cost.

## Comparison contract

Start from the fixed driver at `5a5cb3c7` and the
current [bank checks](collective-protocols.md#simultaneous-pin-experiments).
Continue with a single local workload and one proof
thread, up to four simulator processes within a replay.
Do not edit the sources under an active simulation.
Keep the existing [fleet budget](collective-opportunities.md#replay-decision)
for verifying a migrated caller. No second large
fleet replay planned. Use fresh `language-*` tags.
Limit the first proofs to the current Std toolchain.
For small correspondence checks or searches allow
up to 1.8 million live cases, 50 million transitions
or raw port ticks and 20 CPU minutes per partition.
Use input enumerations or record the seed. Check
agreement with independent answers, counterexamples
to weaker contracts and identity of the lowerings.
Decide any further pin comparisons before spending
their budget. Keep old and failed receipts locally.
Stop on invalid comparisons or resource pressure.

Account separately for data ownership, public wire
times, local contacts, installation, TX payload,
aggregate host work, elapsed time through release,
timing error and credit limits. Check any gains
against the closest alternatives, including direct
interactive computation. Use the [project checks](../validation.md)
at closeout. No layout, network service, publication,
cleanup or submission.

## The first contact and the missing state

[Flow.first](../../Pinwheel/Collective/FlowContact.lean)
is one rule for both layouts. Let p be the previous
detector phase, zero when free. Among contacts at
4, 5, 6 and 7 take the **first** t with

    t ≥ p, the bus low, and (the private mask low or t ≤ p+1).

Use zero if there is none. The last inequality is the
detector hearing its own low. The next opportunity
arrives twelve ticks later. `overlap` and `split`
identify this rule with both previously checked slot
tables. In the overlapping layout 5 is a renewal if
anyone participated. Even a negative vote can renew.

What must cross a boundary? Observe the right to speak
after **any** allowed continuation. Keep prior output
and accumulated charges separately. The answer depends
on which continuations the caller may give.

| Continuations | Classes of the five phases | A separating question |
| --- | --- | --- |
| Always renew both | 0, {4,5,6,7} | Can I speak now? |
| Ordered releases | 0, {4,5}, {6,7} | Can I speak after releasing late holds? |
| All | 0, 4, 5, {6,7} | What if a late vote arrives as the early hold expires? |

[Flow.two, three and four](../../Pinwheel/Collective/FlowMemory.lean)
prove equivalences, including the sufficiency direction
for unbounded continuation lengths. These are local
observations. A future observer of the full private pin
history has a different interface. The separating
questions use silence or one other free speaker.

Write a, b for the early and late votes, c for the early
renewal marker. `ordered_iff` shows the simple release
law is exact on **all** previous phases iff a or c or
not b. When it fails, a listener already suppressing
itself at 5 sees the new low at 6 while a listener at 4
may escape. If the latter also requests a late hold,
the two phases agree again. This gives the separate
test in `forget_iff` for discarding their distinction.

The [two-site example](../../Pinwheel/Collective/FlowMemory.lean)
`hidden` is stronger than a disagreement on a made-up
starting state. After the first four slots the two
public vote histories, both accumulated charges at
both sites and all three-state summaries agree.
One listener is held at 4 in one run, 5 in the other.
The next two identical instructions produce different
public answers. Try this on the actual pins.
Local builds `build/collective/flow-proof-01..02`.

## When the connection works

[Flow.run](../../Pinwheel/Collective/FlowProgram.lean)
reads the existing `Duplex.Action` as a pair of polls on
**the same initial set**. A person offers on at most
one side. If free, take a hold at the first positive
vote you listen for. Otherwise renew your own hold on
a positive vote or its marker. A missing renewal frees
you for the *following* slot. To enforce ordering without
inspecting any outcomes, keep the early marker whenever
a late vote is possible.

The state handed on is the function assigning each
participant its current hold. At each step record a
pair of votes. Charge an offer to every speaker and
a detector hit to everyone held **after** the step.
At a join, feed the final state to the next program,
concatenate the votes and add the two charges pointwise.
`compose` and `funded` give the laws, including a
bound of one credit per guard per slot. Reserve one
more for draining the whole program.

[handoff](../../Pinwheel/Collective/FlowPhysical.lean)
starts at a supported guard boundary. After exactly
12 ticks per slot the same physical state satisfies
the contract for the next program with the remaining
credits. `physical` carries the report through the last
blank and derives both dates and the RX sample under
[the existing hypotheses](collective-reciprocity.md#what-the-theorem-checks).
None of these steps feeds the host any intermediate
answers. They require timely scheduled service. The
readout can depend on the entire program, so closing
a prefix and treating its RX bit as a new input is
a separate operation.

### One question under two layouts

[match_overlap](../../Pinwheel/Collective/FlowOverlap.lean)
sends a negative vote on behalf of each ready person
who does not vote yes. In separated time the late
vote can be ignored. In overlapping time it supplies
the very pulse sustaining the early holds. If each
data step starts with a nonempty pool, both programs
agree on final availability, all primary answers,
every offer count and every detector count. The
lengths and their costs in TX cells need separate
accounting. An external veto may only be moved to
the local encoders if they know it.

A single never-targeted participant suffices.
[decisions and dispatch](../../Pinwheel/Collective/FlowExamples.lean)
verify this condition for greedy admission and the
ordering condition for every mixed-role dispatch,
respectively. Even turning every listener into a
speaker on a later row needs no new state.
Remove the condition on presence and have one
participant vote itself out three times. The
overlapping layout gives **101**, the other **100**.
The [revival compiler](collective-revival.md)
needs precisely the discrepancy.

Local single-thread builds `flow-proof-03..06`.
Direct checks of `four`, `hidden`, `handoff`, `physical`,
`match_overlap`, `decisions` and `reported` use at most
propext, Classical.choice and Quot.sound.

## The scheduling test

Suppose an abstract instruction releases the participants
held on B after an A vote. If B was silent we can omit
the B marker **during that vote**. They still miss the A
vote. They are ready for the next instruction. No extra
slot. The check uses the declaration of a quiet side.
A mask that happens to have no speakers in today's
input earns no such saving. Clearing A also requires a
quiet B for the three-state contract.

[Flow.price](../../Pinwheel/Collective/FlowFusion.lean)
proves the local rewrite for an arbitrary suffix. Offers
are unchanged. The missing detector charge is one iff
the participant was held just before the release.
A shorter program also has a smaller initial credit
and an earlier drain. Recompute both reports. A decoder
that reads dates from the old schedule is unsafe.
Build `flow-proof-07`.

## A vote as a building block

Use one set of speakers and a set of listeners.
If any speaker is ready, put all ready listeners on
hold. Schedule it at A or B. Keep both markers.
A group of these instructions can compute a whole
Boolean matrix times a vector if none of its speakers
are also destinations. Test that noninterference rule.
Where it fails, instruction order should be observable.

### A register without a processor

For n positive, split an address into k row bits
and n−k column bits. Make one site per bit, its
complement, each row, and each (output bit, column)
pair. A ready bit means one. Store zero as an A hold.
At the start all work sites are ready. Try the
following operations for a table f.

1. Each ready bit parks its complement on B and
   parks every address needing a zero there.
   Each remaining complement parks every address
   needing a one there. Cost 2n. Expect just one
   row and one column per output still ready.
2. Each row can park the column sites where f
   has a **one**. One private test bit at a column
   site for each such table entry, one B slot per
   row. After the right row speaks, each output
   should have a free column site iff it needs zero.
3. Release A, keeping B. All old data should be
   free. Give each output one A vote from its
   column sites. Release B after the last vote.
   If correct, the new data represent f(x) and
   all work sites are ready again.

Predicted price with the release packed into
the last vote, before installation or readout,

    sites = 2n + 2^k + n·2^(n−k)
    slots = 3n + 2^k + 1.

Prove the computation and the reuse rule for
arbitrary bit positions. Test the empty side
of a split, unbalanced splits, edits to reached
and unreached entries, and the interrupted
renewal. Check whether a truth table really
needs so many sites and slots by counting the
choices any schedule can distinguish. Compare
with a host, the [phase register](collective-switches.md)
and [crossed address banks](collective-handoff.md).
Keep the [comparison contract](#comparison-contract).
No change to the electrical or digital primitive.

### When order can be ignored

[Flow.matrix](../../Pinwheel/Collective/FlowVote.lean)
gives the exact final state if each voter is outside
the union of all destinations in the batch. A listener
takes a hold iff initially free and some directed path
of length two leads from a ready speaker through a vote
to it. Repeating a question does not change that set.
It changes time and can change both costs.
[order_free and order_matters](../../Pinwheel/Collective/FlowBatch.lean)
exhibit both sides. Two free speakers trying to inhibit
each other leave a different person in charge depending
on which goes first. This is why sorting arbitrary votes
by mask is unsafe. Builds `flow-proof-08..10`.

### All transformations, with a one-slot switch

The construction works. [Decode](../../Pinwheel/Collective/FlowDecode.lean)
identifies the unique surviving addresses,
[access](../../Pinwheel/Collective/FlowLookup.lean)
identifies the bits that a row can change and
[written](../../Pinwheel/Collective/FlowWrite.lean)
reestablishes the register invariant, including
every work site. These proofs use the same matrix
rule for **four** mutually dependent batches. The
order between batches matters.

In [Flow.execute](../../Pinwheel/Collective/FlowTransform.lean)
a single fixed sequence realizes the ordered product
of **any** list of functions, for all inputs. It
requires complete enumerations of the sites, bit
positions, row positions and row addresses. The
size formula holds for nonempty bit lists. This
is a finite transformation monoid with a direct
code for bits as availability. The compiler need
never receive an intermediate address.

There is a revealing edit. Leave out the release
of A in each table. The same payload now computes
x ∩ f(x), interpreting x as a
set of ones. The missing operation was precisely
the right to write a one over a zero. See
`select`. Local builds `flow-proof-11..15`.
The programs still need a source of initial bits,
credit, timing and a reader to be useful.

### Removing operations

Test necessity for this **particular** representation.
First keep A forever. With B available for workspace,
are deletion-only functions exactly the boundary?
Then dispense with B altogether. Allow even a
conditional release on a negative answer, as well
as silence when all participants are lost. Allow
any number of initially ready helpers, provided
they are ready again at the end.

Try to separate this last model by the **coincidence
of pairs**. If the required outputs include a state
where every given speaker and listener are both free,
yet somebody else is held, a final step deleting one
on a signal from the other looks impossible. Can the
same reasoning be repeated backwards over the whole
program? Try the complete three-bit register. Challenge
any supposed bound with one and two bits, and with
one-hot addresses, where the pairs are very different.
No bound on raw, unstructured phase programs follows.
Use the same proof and small-search budgets.

### A forbidden pair, regardless of the number of helpers

[Flow.sharp](../../Pinwheel/Collective/FlowSealed.lean)
proves that keeping A and recycling B gives exactly
the functions which only remove ones. They may be
highly nonmonotone in the input set. For example
retain a bit only if its two neighbors disagree.

[Flow.thin_single and thin_comp](../../Pinwheel/Collective/FlowPair.lean)
give a different obstruction for a single hold.
Allow even an arbitrary oracle to choose on each
negative answer between staying put and freeing
everyone. Every program satisfies at least one
of the following.

* Every result is its input or the all-ready state.
* There is a pair i,j (possibly the same site)
  such that **no** partially held output has both
  i and j free.

For one step with a speaker i and listener j, such
an output would imply both started free, i spoke
and j took a hold. Contradiction. With no such
interaction the first case holds. For composition,
the second program either supplies the forbidden
pair or preserves the obstruction of the first.
[Both layouts](../../Pinwheel/Collective/FlowOne.lean)
meet the hypothesis when the separated layout
does not use late listening. This includes the
empty-set revival rule in the overlapping layout.

[Flow.direct_rigid](../../Pinwheel/Collective/FlowRigid.lean)
then forces **identity** for every surjection of
three or more direct bits, with arbitrarily many
initially ready helpers returned ready. For any
pair, request the two bits free with a third held.
This works even more easily for helpers. Hence
only the first case remains. To reach a particular
partially held state one must have started in it.
The all-ready input can only stay there. One-hot
codes fail the pair test. The result explains why
the [one-hot compiler](collective-revival.md) can
cycle through arbitrarily many states without
contradicting the lower bound.
Builds `flow-proof-16..19`.

### Two direct bits really are different

[TwoBit.universal](../../Pinwheel/Collective/FlowThreshold.lean)
implements **every** transformation of two bits in
eleven slots with six initially free helpers, all
returned free. Use only A. A one-bit register can
borrow the second bit initialized to one and keep
it one at every boundary.

Four comparisons leave one of four input tags
active, using two complements. Visit the possible
outputs 00, 10, 01, 11 in that order. For target
y all tags mapping **elsewhere** vote, without any
listening. Omit the marker. A negative answer
resets the entire group. This is the decisive
difference from a permanent hold.

After each such poll except the last, run one
instruction.

| After | Instruction | Why earlier results survive |
| --- | --- | --- |
| 00 | Anyone can silence both bits | No earlier results |
| 10 | First bit silences second | 00 is already silent |
| 01 | Second bit silences first | Neither 00 nor 10 can vote |
| 11 | None | The reset itself writes 11 |

Before its reset, each input retains its private
tag through all these writes. Afterwards all tags
are live. The tag of the original input can now
veto every subsequent reset. This gives a
programmable four-state machine, even with only
one hold. Three direct bits destroy this
universality. Builds `flow-proof-20..21`.
[The tag operations](../../Pinwheel/Collective/FlowSmall.lean)
use the same slot semantics as the general compiler.
No optimality claim about eleven or six.

### Getting the answer out

[Flow.layout](../../Pinwheel/Collective/FlowLayout.lean)
enumerates the required sites even if one side of
the address has no bits. Row bits are least
significant. [Flow.device and resources](../../Pinwheel/Collective/FlowSchedule.lean)
cover the concrete program for k row bits, l column
bits, n = k+l > 0 and d tables. They include one
setup vote and one output vote.

    q = 2n + 2^k + n·2^l
    T = 2 + d·(3n + 2^k + 1)

[Flow.readout](../../Pinwheel/Collective/FlowProbe.lean)
works for any program. Give a chosen set the last
A vote, with no listeners. Every prior slot takes
an empty measurement mask. These all count one.
The meter addresses T at the final edge if a
chosen participant is ready, T−1 otherwise.
Return one at address T only. With that mask
and policy, `device` proves the RX sample is the
specified bit of the composed answer. It assumes
the named connected executions, release, stability,
meter and readout contracts. It does not prove an
installer meets them. Builds `flow-proof-22..24`.
Direct axiom checks of `order_free`, `execute`, `sharp`,
`direct_rigid`, `TwoBit.universal`, `device` and
`resources` use at most the three standard axioms.

### The price of being able to change the program

There are 2^W maps where W = n·2^n. Fix the register
code, label the q sites and ask for the answer back
in that code, before readout. Each slot has three
offer choices and four listening choices per site
and at most four marker choices globally. Padding
with always-renewed silent slots preserves the
result. If all functions fit in t slots, then

    W ≤ (q·log₂(12) + 2)·t.

This counts entire programs. A smaller set of
writable cells needs at least W binary choices in
any fixed-length description. The row lookup
reaches that latter bound. Each truth-table bit
occupies exactly one private listen bit.
All other cells, service times and wiring can
stay fixed. The claim is for programming the full
state transition. It does not bound a single run
with a known input or a host that follows the
live address.

Set R = 2^k. The table alone takes
q = 2n+R+W/R and t = 3n+R+1. A power of two
near √W makes **both** within a constant of
the best possible worst dimension. For n=8 and
k=5 that is 112 sites and 57 slots, before
installation, setup and readout. For the product
qt choose n ≪ R ≪ √W as n grows. Then qt/W tends
to one. The lower bound leaves a constant gap.
This is a family of abstract programs. The fixed
length limit on a chip matters at finite n.

## Can the missing phase be an instruction?

The counterexample `hidden` suggests a stronger
test for the language. Order the three conditions

    early < ready < late.

Check monotonicity when the public answers are
fixed. For two different words x and y, at a
differing bit, complementing both reverses this
order. If this forces a different transcript for
**every** input, then the ordered language pays at
least n bits of public answers to complement n
direct bits. Allow arbitrary ready helpers.

Now try to use the fourth class in the full
language. Start in the usual register code, with
zeros held early. Try this on a spare speaker.

1. Be silent and mark A, so all early holds reach 5.
2. Offer B only and omit the A marker. No data site
   listens. The old low at 5 should still catch B
   at 6. The ready sites should stay ready.
3. Offer A only. All data sites listen on A.
   Omit the B marker. The old ones should become
   zeros and the old zeros should wake up.

If correct, three slots and an input-independent
public bus beat the communication bound at
arbitrary width. Can different sites choose
**different** unary maps, including identity and
negation, with the very same public pulses? Try
computing the shortest common schedule for every
subset, charging the number of permanent speakers.
Also try a version selected by a public vote with
no new local instructions after the choice. Ask
whether feedback can then perform a useful
parallel assignment that costs much more in the
ordered language. Keep the comparison sensitive
to which phase a prior operation actually supplies.
Check adverse timing and return to the ordered
boundary after each derived instruction.

Use the [same comparison contract](#comparison-contract).
For exact search allow the four-class quotient
only after proving which input and output
observations it preserves. Separate a lower bound
for constant public answers from one for a general
interactive transcript. Keep the competition
design and pin images unchanged.

### The order invariant

[Flow.ordered_at](../../Pinwheel/Collective/FlowOrder.lean)
proves monotonicity at each site separately under a
fixed transcript. [Flips.bound](../../Pinwheel/Collective/FlowPublic.lean)
proves n ≤ 2t for any t ordered slots complementing
n bits. In fact every input gives a distinct public
transcript. The helper states may even depend on
the input and can end arbitrarily. The words of
instructions must be the same on all inputs. Supply
the complement by means of n host control bits and
the hypothesis would already fail.

How to express the larger language without burdening
each author with an extra state?
[Realizes](../../Pinwheel/Collective/FlowMacro.lean)
is a contract at the **two ends** of a sequence.
For every physical phase representing the incoming
pool, demand the same final pool, public answers
and both charges. The contract is closed under
composition, including across ordinary programs,
and suffices for the same
[physical handoff and readout](../../Pinwheel/Collective/FlowPhysical.lean).
The sequence in between may need all four classes.
Builds `flow-proof-25..28`.

### First executable checks

Write a generator of [votes, slots and releases](../../scripts/collective/flow.py).
`expire` explicitly allows renewal by the vote.
`Release` requires an unconditional release. An
offer set which is empty in today's input still
reserves its slot. Slot ordering is checked before
looking at any initial holds. `rounds` can transpose
separately authored streams and share the same
final-release rule.

The [register compiler](../../scripts/collective/flow_register.py)
and [tests](../../test/test_collective_flow_register.py)
include all 256 maps on two bits, all splits of
one through five bits for a chain, the one-hold
compiler, edit coordinates and workspace reuse.
[Contact tests](../../test/test_collective_flow.py)
include both layouts and the timing counterexample.
`language-unit-01` in the working tree after
`5621f090` passed all 13 tests with
`python3.12 -B -m unittest test.test_collective_flow test.test_collective_flow_register`.
The independent raw-clock replay is a model,
before loading a chip.

An exploratory breadth-first check in
`language-search-01` found a fixed eight-slot
word supporting **all four unary maps at once**.
It needs a simultaneous pair of public pulses.
One pulse per slot seems unable to support even
identity and complement together. Recheck with
a reproducible search, including the count of
reachable states, and test independent choices
and charges on the witnesses.

## Which callers use it?

| Protocol | What the author supplies | What the common layer supplies |
| --- | --- | --- |
| [Admission](../../scripts/collective/admissions.py) | Each earlier job offers. Its conflicting later neighbors listen. The request stays at a separate port. | Ballots, renewal test, overlapping timing, parity and clock check |
| [Mutual commitment](../../scripts/collective/agreements.py) | Each volunteer votes and listens for the other side. | Paired sample, policy address, counts and private clocks |
| [Standing orders](../../scripts/collective/standings.py) | A stream per site. Sample the decision at each rank. | Transposition, setup, comparisons, decision and B release |
| [Mixed roles](../../scripts/collective/opportunities.py) | A stream per site. Select the last comparison on particular jobs. | The very same round scheduler, with different measurement positions |

The last two no longer maintain parallel lists
of renewal markers, policy offsets and actions.
There is one shared check of lengths and quiet
late windows. Each caller still checks its own
independent domain oracle. A trace agreement
against the new slot model alone would be weak.

[The four callers](../../test/test_collective_flow_callers.py)
preserve the following streams relative to
`04cd9b99`. The fingerprints include dimensions,
private words, public strobes, measurements
and policies. They exclude upload framing and
any results.

| Family | Programs | TX bits |
| --- | ---: | ---: |
| Admissions | 2,196 | 307,610 |
| Paired offers | 1,024 | 296,960 |
| Standings | 672 | 197,040 |
| Mixed roles including both fleet cases | 1,305 | 2,080,523 |
| Total | 5,197 | 2,882,133 |

See `language-before-02` and `language-after-01`.
The first pilot `language-before-01` omitted the
derived parity table. Preserve it separately.
The last two checks include that table.
`language-unit-02..03` passed 50 tests, then 51
including all four fingerprints. The callers
use their regular methods and unchanged examples.
The fourth family includes [dispatch](collective-opportunities.md)
as an existing client. Its planned full replay
is also the migration check.

### Price before execution

[install](../../scripts/collective/duplex_install.py)
builds the actual boot images, wiring and scheduled
commands on a split tape with **no** predicted
answers or dates. Its output is used by the
[pin driver](../../scripts/collective/duplex_pins.py).
For q sites and N active slots the same interface
charges the following costs. These are the terms
used in [the independent tests](../../test/test_collective_flow_install.py).

* 3q+6 devices, two words and one commit each.
  The q private Y nets, three group nets and two
  final RX nets exclude the point-to-point hosts,
  clock and reset distribution.
* q+3 fast ports and 2q+3 slow ports. The four
  fast stream families have lengths 8N+13 at
  each site, 6N+6 for the shared strobe, 8N+12
  for the marker and 6N+7 for selection. The
  slow policy stream takes N+1 more bits.
* Round **each** stream up to 64-bit chunks.
  Call their total plus two RX transactions E.
  With D devices charge 5D+E commands, including
  START and RELEASE. They occupy 1225D+248E
  **local** host clocks excluding idle. This
  corrects the units on earlier standings,
  assignment, checkpoint and rectangle results.
  Numerical totals and elapsed times are unchanged.
* The receiver costs at least 1,983 slow clocks
  [including installation](collective-opportunities.md#the-receiver-sets-a-floor).
  Use the actual maximum over the scripts.
  At wall W slow clocks the total chip edges are
  (4q+9)W−736(q+3), accounting for the boot phase.

`language-plan-01` reproduced every predicted
request and its date on all 16 dispatch pilot
inputs, as well as the images, costs and clock
dividers. The large case uses 3,609,833 local
clocks on fast ports and 1,019,463 on slow ports.
A single serial host would not achieve the
reported elapsed time by replaying those commands.
`language-unit-04` passed all 53 targeted tests.

### Paying for the extra class only inside a block

Try admitting raw pulse sequences with a static
check. Before the first contact outside the ordered
rule, require one ordered slot **declaring** A
silent. By that point phases 4 and 5 should either
both have reached 5 or both have woken. From here
the compiler can follow the four classes internally.
Do not move a release across this boundary.

Try the eight-slot selector with ordinary programs
before and after it. Also let data vote themselves.
Use the first B answer as the new value at sites
that are currently ready. Use a second B answer as
the new value where they were held. Recover both
inputs for a constant truth table with one permanent
speaker. Test all four outcomes. Then ask if changing
**one** public offer can determine which of two
private functions each site applies. Keep every
other time and all listening masks fixed. Include
the case where the offer is generated by a preceding
vote. Keep to the existing finite search limits.
Report what a fixed public waveform can do and
what the original ordered fragment can do with
more communication.

### Static rule for timed blocks

[Flow.certified](../../Pinwheel/Collective/FlowAlign.lean)
proves the proposed rule. Even with arbitrary
incoming holds, the A-silent slot makes the
four-class states identical for any representatives
of the same pool. The rest of the block can
use any contacts. The result, public transcript
and both charges are determined by the pool
alone. Ordinary ordered prefixes are allowed.

Use `Slot` in the release scheduler. For a timed
block write `Program(sites, tuple_of_pulses)`.
The constructor checks the alignment condition
on declarations. Calling the scheduler with
raw pulses fails since packing can change
phases. Both kinds of program compose with +.
Internally one additional bitset remembers
who is at 5. Nobody has to supply it at a seam.

`flow-proof-29` and `language-unit-05` passed.
The 54 targeted tests now compare all 14,400
two-site combinations of offers, listening,
markers and incoming phases with the older
transition table. The two histories of `hidden`
are accepted as complete programs and distinguished.
Their common tail fails the standalone check.
The new tests also cover joined blocks, refusal
to infer silence from the data, and the empty
program including its sample.

### What is one broadcast bit worth?

Exploratory `language-select-01..05` reduced
an arbitrary public prefix or suffix to a set
of transformations of the four local states.
The first two checks suggest 84 individual
maps, with a striking missing partition.
Controls in parallel should give 582 distinct
sets of maps. Test these claims afresh from the
first-contact rule.

Consider a site that holds a bit x and gets a
single public choice c. Every site may choose
a different private program before c is known.
Compare these ways of encoding the choice in a
single slot while keeping all other public
contacts fixed.

* A pulse present versus absent, even with
  another unchanged pulse.
* A pulse early versus late.
* Two pulses versus none.

Require sites to return their bits in the
original encoding. Ordinary helpers may supply
an arbitrary prefix and suffix. Test whether the
first choice misses precisely XOR and equality,
and the next two can implement all 16 Boolean
functions of (x,c) **on the same schedule**.
Include changes affecting only one renewal
marker and try to explain the result by a
cyclic order. Check the minimum slot counts,
both incoming phases for zero and the exact
resource assumptions.

Try making the control a vote from other
participants. Count all copies of the control
and all host work. Investigate a useful
collective update including a parity that
would otherwise need a public answer per
bit of state. Keep the earlier comparison
contract for each finite check and decide
pin costs separately.

### Can every register be a voter?

The side that seemed backward in `language-select-08`
was the useful one. The eight- and fourteen-slot
schedules with a choice of both pulses or neither
could not use a live **one** as their source in the
prefixes tested. In `language-select-09..10` a
live **zero** worked even for sites programming
arbitrary updates. `language-select-06..07` record
the nine public gate shapes and the case in which
a single-channel change would need the missing
alternating partition.

Install two sites per bit and two permanent
speakers. At the choice, source bits volunteer
in pairs. Try to have both sites ready exactly
when their original bit is **zero**. This
should put the NAND c of the selected bits
onto the two times at once. Let both copies
of every bit, including all voters, execute
their own private table

    xᵢ ← Fᵢ(xᵢ,c).

Check whether this becomes a closed instruction
on arbitrary width, with one NAND and many
different updates per instruction. Keep all
table and source selections local to the pair.
Ask whether every bit needs to be doubled, what
happens with a missing copy and when fewer
instructions suffice. The focused test is
conditional toggling of many registers after
a collective decision. Build an independent
sequential oracle, measure distinct public
messages, and charge all service before drawing
a comparison. This reuses the alignment, report
and pin contracts. No extra logic in the device.

### First-contact synthesis

`language-select-11` repeats the search with a
[separate implementation](../../scripts/collective/flow_synthesis.py)
of first contact. Reproduce with

```sh
PYTHONPATH=scripts python3.12 -B -m collective.flow_synthesis
```

Keep all four states and the two available
incoming representatives of zero. For a fixed
public word keep the **set** of transformations
the private listening times can induce. Extending
by one public symbol closes this set under each
possible local choice for that symbol. Breadth
first search exhausts 265 sets when only one
public pulse per slot is possible, 582 with both.
The latter cover 84 transformations. The numbers
of ranks 1 through 4 are 4, 72, 7 and 1.

One pulse per slot never supports both identity
and complement on the same fixed word. A permit
for two pulses suffices in eight slots, including
both constants. Three suffice for complement
alone. For the binary tests enumerate one varying
slot between any fixed prefix and any fixed suffix.
The prefix need only remember the images of
4,5,0. The suffix determines whether each local
state yields 0, 1 or an invalid late hold. During
the choice every site uses the same private mask
in both branches. Different sites can still choose
different masks.

| Public variation | Functions available together | Fewest slots for that set | For XOR alone | For all conditional unary updates |
| --- | ---: | ---: | ---: | ---: |
| One pulse on or off | 14 | 18 | impossible | impossible |
| Early or late | 16 | 15 | 6 | 9 |
| Both or neither | 16 | 14 | 6 | 8 |

Here “conditional” means a site keeps its input
in the first branch and can apply any one of
four functions in the second. The first row
misses exactly XOR and equality, even allowing
arbitrary length. These are finite exhaustive
results for **one varying slot** with exogenous
public symbols and a direct output bit. They
do not price generating those symbols or rule
out other kinds of interaction.

### A cheaper way of generating the control

Try giving the instruction two scratch sites
**in total** instead of duplicating every bit.
First vote on A from any subset of ready data.
Both scratch sites listen, so they now store
the inverse of the OR c. The next instruction
can use their readiness at its sixth slot
to send both pulses iff c. Program those two
sites to end ready. Ask every original bit to
compute its private update using c, including
the sites that contributed to it. With fixed
speakers for the other pulses, expect 9 slots
and n+3 sites for conditional updates or 15
slots and n+4 sites for arbitrary binary ones.
Try mixing both instructions at one register
width and using a one-bit broadcast edit to
change every output bit. This is outside the
one-varying-slot lower bound. The common
answer is encoded twice by the interaction.

### A closed update

[Bank.step](../../scripts/collective/flow_logic.py)
implements both layouts. Store one as permission to
speak and zero as an early hold. A set of sources S
and one four-bit table per logical site specify the
instruction. Entry xᵢ + 2c determines the next bit.

| Layout | c | Sites | Slots | Conditional only |
| --- | --- | ---: | ---: | --- |
| Single | OR of S | n+4 | 15 | n+3 sites, 9 slots |
| Paired | NAND of S | 2n+2 | 14 | 2n+1 sites, 8 slots |

Empty selections produce false in both. Conditional
instructions leave x unchanged in the false branch.
A mixed program reserves the larger site count
throughout. Charge one additional load slot and one
final question for a single requested bit. Broadcasts
alone need no readout. The private program is static.
Service must still feed and drain the streams.

`language-logic-01..02` check the basic cases and
a damaged echo. [Tests](../../test/test_collective_flow_logic.py)
check all 8,192 combinations of layout, source mask,
table pair and starting register at width two. A
four-instruction program at width five went through
the independent clock model on all 64 inputs and
layouts with both copies agreeing after each step
in the paired case. At width eight a broadcast flip
uses just **two possible public words** before
readout, across all 256 inputs, for either layout.

Deleting either half of the echo can be fatal.
At width two with a single copy, input 01 votes
on its low bit to flip both bits. The result is
10. Remove the early pulse and it is 11, remove
the late one and it is 00. All three are valid
registers. A clean boundary cannot detect a lost
pulse. `language-unit-06` caught a bad test policy
for the damaged example, which lacked the read
slot. With the explicit query, `language-unit-07`
passes all 59 focused tests.

Next check the absence of a conditional flip on
one varying side using the circular order of the
four local states. Prove the two control layouts
at arbitrary width and follow a few short chains
through the pins. Treat fixed-word synthesis,
per-site updates and generation of the shared
word as separate obligations.

## The whole local algebra

Place the four continuation classes on a circle in the order
**ready, 4, 5, 6**. State 7 belongs with 6. A continuation
with a fixed public word and a fixed listener asks whether
this site will be held. Which subsets of the circle can
possibly answer yes?

**Exactly the 14 circular intervals**, counting everything
and nothing. An alternating set, for instance ready and 5
without 4 and 6, is impossible. The test for being held
itself picks three consecutive points. The inverse image
of any interval by any contact is again an interval.
[Arc.pull](../../Pinwheel/Collective/FlowCircle.lean)
proves the finite step. Induct backwards over a word.
[ask](../../Pinwheel/Collective/FlowCuts.lean) compiles all
14 tests to at most three contacts.

There is more structure. Here is the full list of maps of
future state under a single local word.

| Distinct outputs | Choice | Maps |
| ---: | --- | ---: |
| 1 | Any constant | 4 |
| 2 | Cut two of the four gaps, choose the two labels in order starting with the block containing ready | 6 × 12 |
| 3 | Seven exceptions | 7 |
| 4 | Identity | 1 |

For two outputs, distinguish the labels by a later question.
This is possible by [four](../../Pinwheel/Collective/FlowMemory.lean).
The pullback must cut the circle into two intervals. Conversely
[steer](../../Pinwheel/Collective/FlowTwoValues.lean) tests
the interval, turns all holds into ready and ready into 4,
then sends that pair to any two prescribed labels.
[wide](../../Pinwheel/Collective/FlowShapes.lean) lists
the identity and seven words of length at most two.
Prepending any contact either stays in this list up to
equivalence or drops to at most two outputs. Prepending
cannot increase image size.

This gives a [normal form and a compiler](../../Pinwheel/Collective/FlowNormal.lean).
Every local transformation has a representative of length
at most 13, with no minimality claim for that compiler.
`flow-proof-30..34` check the arguments in Lean. The count
4 + 72 + 7 + 1 = **84** agrees with the independent
first-contact enumeration. Replacing a site by a shorter
representative may change the public word, other sites,
charges and timing. The theorem does **not** license
that optimization in a group.

A useful corollary is [no_toggle](../../Pinwheel/Collective/FlowCircle.lean).
Change one side in one slot, even its renewal marker,
with the same listening times. The two inverse images
of any interval in that slot are nested. The common prefix
preserves inclusion. Hence any starting states whose
answers change have to change in the **same direction**.
XOR and equality require opposite directions. Two pulses
together, or a change of pulse position, escape this
bound. A machine that observes a decision once as a
single pulse has less control over a bit than one that
can also echo that decision. The two scratch sites
supply that difference on this chip.

The first joint import of the local algebra and
the rest of the language caught a reused name
(`ask`, also `effect` on inspection). The algebra
now lives inside `Flow.Circle`. All joint imports
succeed in `flow-proof-35/joint.log` with the
three standard axioms for `effect_iff`.

## Closing the waveform

A local program can assume a sequence of public pulses.
Its offered pulse in each slot is determined **before**
that slot's public answer. Try checking a whole interaction
by giving each person the same proposed public sequence.
Independently verify their offers, final state and charges.
If the offers join to the proposed sequence at every step,
causality should force the actual execution, including
time, with no boundary interpretation by the host.

Test this method on a short complement and on closed
Boolean updates. Separate the private truth tables
from the work of generating control signals.
Use the same physical assumptions and budget as above.
Try proving resource bounds on whole classes of computations
directly from the public transcript. In particular, with
local independent input bits, can any use of timing,
feedback or arbitrarily much local state beat one
observation of a shared OR per bit in computing parity?
What changes if we require local outputs at every site?
Distinguish these costs from those of installing, serving
or reading a program.

### Challenge the site count

Two contributions need not imply two people. Try the
existing longer LOW profile for the data relay. If one
fire at offset 0 can cover 4 through 7, a selected
zero can send both pulses alone. Both copies of
every direct bit ought to collapse to **one**.
Try replacing all unconditionally spoken ones by
a single additional even-phase TX stream paired
with the odd renewal stream. Keep the 12-tick
interaction period and use the same private
listening programs. Compare all outputs, charges
and observer masks with the paired computation.
The initial load and final question may occupy both
times. Test whether that is observable.

A six-tick refractory time would break the old
four-tick interleaving of meter and relay drain.
Check that counterexample explicitly before
trying to separate the drains. Price any extra
wall time, controller and service. Treat this as
a new back end for the same language. Do not
transfer the previous RX, launch or drain proofs
by assertion. Start with local deductions, then
the bounded clock checks above after the fleet
replay. Decide on pin budgets from those results.

### A local proof rule for feedback

[Chorus.Agrees](../../Pinwheel/Collective/FlowChorus.lean)
asks for exactly two checks.

* Run each private program against the proposed public
  word. It must make exactly the proposed contributions.
* Join the contributions pointwise by OR, separately at
  the two times. Recover the proposed word.

Every schedule admits such a certificate and it is
unique. In the first slot a site can only offer from
the incoming state. This determines the public answer
and hence the next state, so induction suffices.
The certificate returns the actual bill for each guard
and final state. Only the actions are installed. The
claims about the waveform belong to the proof.

[Moves](../../Pinwheel/Collective/FlowMove.lean)
hides the bills when a client wants only the state.
It composes by list concatenation and by folding a
list of instructions. It keeps the universal incoming
phase condition of `Realizes`. The last vote can still
use the [probe](../../Pinwheel/Collective/FlowProbe.lean)
and the same measurement policy.

### One compiler argument for both banks

[Logic.data_ok](../../Pinwheel/Collective/FlowLogic.lean)
checks each truth table, both inputs, both values of
the claimed control bit and each possible offer.
At the sixth slot a selected bit contributes exactly
when its old value is zero. In particular, it is
possible to vote and to be rewritten. A fixed speaker
never listens. It pays five offers for a conditional
instruction if alone, three and two if split. A general
instruction costs seven and five for the two speakers.

[Prediction](../../Pinwheel/Collective/FlowDirect.lean)
uses one quiet alignment followed by this local
calculation. [closed](../../Pinwheel/Collective/FlowControl.lean)
reduces the entire feedback check to whether the two
halves of the sixth slot both equal c.
[paired_ok](../../Pinwheel/Collective/FlowPaired.lean)
discharges it by duplication.
[scratch_ok](../../Pinwheel/Collective/FlowScratch.lean)
discharges it by the extra vote and two constant-one
programs. [Implements](../../Pinwheel/Collective/FlowBank.lean)
combines either with load, arbitrary finite chains
at fixed layout, exact slot count and conditional RX
for any named member. The hardware assumptions are
those of `Readout` for the **ordinary split** layout.
The finite private proofs and the group arguments do
not prove Python emits those schedules. Check that
independently.

Local builds `flow-proof-36..45`. Retain 40 for a
malformed namespace footer in the first move build,
44 for the `single` name conflict exposed by joint
import. The corrected joint check at 45 includes
both layouts, final readout and certificate uniqueness.
Only the three standard axioms appear.

The [cost of a shared question](collective-questions.md)
connects this language to adaptive decision trees.
A lower bound applies to every local encoder, including
programs with the extra phase. Test where it is sharp
and where changing the representation defeats a
different lower bound.

At linear width, [three broadcasts](collective-inplace.md)
can exchange **any** two register states. This
gives another universal compiler and a very
different time and space tradeoff. For a short
fixed program with no need for arbitrary updates,
[conditional inversion](collective-polarity.md)
costs only three slots and one temporary site.

[Complete crews or no booking](collective-crews.md)
asks whether one shared failure condition can control
a whole subsequent calculation. Try letting the
bidders remember it themselves.

## Full-scale caller replay

[The fleet passed](collective-opportunities.md#fleet-replay-on-both-digital-models)
as planned, including exact agreement of all 16 sessions
with the pilot results beyond source-only and partition
fields. End-to-end planning, public cost and the bound
on the comparison model survive the switch to the common
compiler. Installation still incurs interactive service
on every port. All later proofs about a host-free handoff
concern the **choice** of the next instruction.

[Four commands](collective-core.md#four-commands-suffice-and-a-tiny-program-needs-all-four)
now suffice for any direct state change. Forbidding one
independent listener can cost exponential time. The
[population law](collective-core.md#one-representative-per-role)
shows when a few representatives suffice to check an
arbitrary number of copies, including timed blocks.

## How much information can cross a handoff?

The [fixed rhythm](collective-core.md#can-one-public-bit-and-one-private-bit-suffice)
makes it easy to confuse three prices. There are bits in
the installed program, votes on the shared wire, and
distinguishable states at a recipient. How much of the
second can reach the third? Hold the initial phase,
listening masks and renewal schedule of the receiving
sites fixed. Allow arbitrary senders, even a different
population of senders in each experiment. After t slots
require direct outputs (ready for one, A hold for zero)
at all designated receivers. No private path from the
senders, no intermediate change of program by a reader.
Ignore the separate meters and the later drain dates.

**Prediction.** The best possible alphabet has
(4ᵗ+2)/3 symbols. All A votes matter. A B vote matters
only if some A vote occurs **strictly later**. Try to
keep the A bits and exactly this part of B in 2t−1
receivers for t positive. If correct, this is also an
event log in which an A pulse commits earlier events.
Can a subsequent program act on the committed history
with no external index, scan for the last pulse or
second copy of the payload? Compare the answer with
the cost of sending the flags separately, using late
holds directly, and a receiver that can read the wire
and compute at the host.

Check both directions in Lean including arbitrary
detector phases for the upper bound. Use the same local
proof and small search limits as [above](#comparison-contract).
Before any further pin runs price the particular
installation. Compare the whole final register, replies
and costs as well as the requested answer.

### The last early vote

Call a snapshot blank if there is no A. Otherwise
use the entire word **strictly before** the last A.
Its length supplies the position of that final A.
[Horizon.direct](../../Pinwheel/Collective/FlowHorizon.lean)
proves that equal snapshots give equal direct bits.
Before the last A, identical histories and controls give
identical phases. At the last A, the new early-hold bit
depends on the previous phase, A and its listener. It
is independent of B. With no further A it can only be
retained or cleared by a marker. The proof uses all five
phases, with no ordering requirement.

[Horizon.capacity](../../Pinwheel/Collective/FlowHorizonCount.lean)
allows an arbitrary list of messages, a different network
for each, any feedback visible in the raw votes and
arbitrary sender and receiver offers. Fix each receiver's
starting phase and sequence of listener bits and markers,
and require a common length. If the direct output
registers identify the message, there are at most

    1 + 1 + 4 + … + 4^(t−1) = (4^t + 2) / 3

possibilities (one at t = 0). The first 1 is blank.
Thus a four-slot transaction has up to 256 raw transcripts
but at most 86 direct results. `Horizon.bits` gives one
independent bit at t = 1 and at most 2t−2 for t ≥ 2.
The conclusion does not hold for arbitrary phase readout,
varying receiver programs, new message-dependent markers
or reading the guard dates. The number of receiver bits
is a separate bound.

Another consequence, `Horizon.distinguish`, answers a
minimality question from the [binary compiler](collective-core.md).
Two sites starting in the same phase can end with
different direct values only if at least one listener
choice differs. Arbitrary separate offers cannot replace
that distinction. Local `flow-proof-188..189`, standard
axioms. Attainment still needs a single programmed
network serving the entire alphabet.

### The matching program

[Horizon.exact_size](../../Pinwheel/Collective/FlowHorizonExact.lean)
attains the whole alphabet with two independent
transmitters and **2t−1 receiving sites for t > 0**.
`receivers` proves that fewer direct sites cannot
hold all those possibilities. The formula also covers
the empty schedule with no receivers.

* Use one marker site per A position. It listens at
  that A time only. Its output is ¬A.
* At each position j except the last, a data site
  listens at B once, then at every A strictly later.
* Keep both holds until the final slot. Suppress the
  final B and release its holds during that slot.
  Keep A throughout. The [cell proof](../../Pinwheel/Collective/FlowHorizonCell.lean)
  gives a data output of **Bⱼ OR no later A**. A past
  B hold protects the site against all those A votes
  and always wakes at the end. If it missed B, the
  first later A takes it out of circulation.

Each [record](../../Pinwheel/Collective/FlowHorizonEntry.lean)
is thus legible in parallel. The held marker of greatest
index reveals the cut, or there is no such index. Before
that cut read back every B bit. All later data sites are
ready. To supply a particular nonblank record, send its
prefix, one A, then silence for the rest of the frame.
Two sites suffice, one per time in a slot. Only their
offer bits depend on the message.

The [handoff](../../Pinwheel/Collective/FlowHorizonWire.lean)
works more generally. Offer from an existing register
on any prearranged subsets. The wires take two ORs per
slot. A site may only offer on one side in a slot.
The program preserves the input register and returns
the record in the same direct format. No host needs to
locate the last A. Local `flow-proof-190..193`, including
the joint checks in 193 with standard axioms.

### Payload or pending state?

[Horizon.full_rate](../../Pinwheel/Collective/FlowHorizonPairs.lean)
packs two independent payload bits per nonfinal slot.
Complement the A bit at the transmitter. Use the B bit
as is. Append one fixed A. Every nonfinal marker and
data cell now contains its own payload bit in direct
form. Thus at t ≥ 2 slots the `2t−2` bound is attained.
For t = 1 a single A bit already attains the limit.
This use leaves the final marker constant.

`pending` and `reveal` give the other interpretation.
Send a possible B in the first slot, then silence in the
second. Omit the scheduled B release. Both snapshots
are blank. Now the first data site can still be ready
or on B hold. The same single A continuation leaves
it held early in the first case and free in the second.
Local `flow-proof-194`. A snapshot by itself is an
unsound substitution rule inside an unfinished program.
The direct boundary removes the pending state.

### Attach a listener to an existing computation

The proof so far uses senders with unchanged registers.
Can a packet we already need for another purpose also
leave a record? Try extra sites that never offer, with
their own private listener schedules. Require the
original sites to retain **all** their charges and
phases and the same public votes, even across
unordered contacts. Calculate the new charges locally
and give the resulting registers to the next program.
Then test the cost of selecting just a few positions in
the record, or asking for pending data. Try a repair
queue driven by later confirmations and earlier vetoes.
Use the same small experiment bounds and test a direct
single-answer alternative.

[Tap.execute](../../Pinwheel/Collective/FlowTap.lean)
proves the general rule. Write the extra listener bits
beside any schedule. Projecting the combined execution
gives the same raw transcript, old phases and both
charge vectors on the old sites. Each new site pays
zero relay hits. Compute its detector hits by counting
the contacts after which it is still held. `Tap.seq`
carries the absolute slot index across concatenation.
`Tap.realizes` lifts a program contract to include all
these results for new receivers starting ready. No
ordering restriction. Extra wire loading and skew are
outside this digital model.

[Horizon.monitor](../../Pinwheel/Collective/FlowHorizonTap.lean)
specializes the operator. Any selection of positions,
including copies, can become fresh register bits. The
original interaction can use feedback. It must keep
both sides up to a final slot with neither a B vote
nor a B marker, while keeping A through the end.
The clocks of the existing sites never move. Cost in
active slots is zero. Each extra listener still needs
a private net, the TX bits and a relay and detector
in the ordinary installation. Local `flow-proof-195..196`.

### A listener is active during drain

[Python](../../scripts/collective/flow_tap.py) exposes
`tap(program, streams)` and `record(program, positions)`.
Select `(A,j)` to remember a mark and `(B,j)` for a flag
or an uncommitted position. Repeat addresses for fanout.
The [tests](../../test/test_collective_flow_tap.py)
check the old private TX, shared TX, original guard
costs and answers, the full record alphabet and inverse
decoder through five slots, and raw clocks through three.
An existing timed gate, split table and admission program
also accept arbitrary passive schedules.

An overly strong test **failed** in `language-horizon-01`.
The full bus is different after the trailing blank.
02 and 03 isolated the two-slot witness. A and B both
present once in slot zero, neither in slot one. Two
original sites, each with one offer. The blank ends at
tick 36. The two original relay drains end at 44.
Each new site made zero offers and drains through 48.
The OR gains ticks **45 and 48**. The old final pulse
spans one tick. When a relay still has credit it spans
two and repeats four ticks later. Both original date
pairs remain (44,86), the meter hits at 38,42,46 in
both cases and the policy sample is unchanged.

04 passed all six tests. They now require the same
active wave including the blank, every original relay
and detector trace, meter hits, sample, answer and
**exactly** the extra drain ticks. If the old minimum
number of offers is m, the added relays together
contribute 2m ticks at the original bus end plus
4k+1 and 4k+4, 0 ≤ k < m. This follows from the
raw drain model with aligned phases. A zero-offer
site already in the program hides that difference.
No claim of analog isolation. A consumer looking at
the whole bus must know where the transaction ends.

### Test a repair policy

Let A at position k confirm every earlier position
j < k. A B vote at j raises a veto for j. The site
for j is now ready iff the item is still unconfirmed
or vetoed. Try running the [greedy priority rule](../../Pinwheel/Collective/AdmitGreedy.lean)
on just those sites, with a separate private conflict
row per site. The old log, the selection and a proposed
variant using the receiving sites themselves as B
sources should agree with an ordinary software queue.
Measure a probe of the full record separately from a
single scalar query. Compare co-location with separate
senders and a host that already knows the inputs.
Use the same local search limits. Preserve timing misses.

[Queue](../../scripts/collective/flow_repair.py) first
uses one site per reporter and one for the cumulative
marks. Reporter i may flag any j ≤ i. Store only the
n data positions. The final mark, at n, commits all
positions unless vetoed. In a second pass, every ready
job speaks once in order. Its later neighbors listen
for their own conflicts. A job still ready at the end
has won. The policy can inspect any one grant or a
function of their number. The program never calls the
software scheduler.

Separate receivers take 2n+1 sites. Put each listener
on its own reporter to get n+1. Its first opportunity
to be held is at its last possible offer. With a
conflict path on eight jobs and just a mark at one,
grant 1,3,5,7. Have reporter 7 now flag job 0. Grant
0,2,4,6 instead. [The test](../../test/test_collective_flow_repair.py)
finds **one changed EXCHANGE64 payload bit** at site 7,
with the same images, wiring, host request times and
budget. Grant counts agree. The selected bit changes.

`language-horizon-05..06` exercise both variants.
07..10 cover all 8,192 three-job cases, 16,384 raw
replays. Each of the four partitions used 21,381,120
raw port ticks. Reproduce from the root with

```sh
python3.12 -B -m unittest test.test_collective_flow_tap test.test_collective_flow_repair
python3.12 -B -c 'from test.test_collective_flow_repair import compare3; print([compare3(i) for i in range(4)])'
```

**A failed placement.** Reporter 0 flags 0 then
tries to flag 1. Co-location puts it on B hold
before that second offer. With a final mark at two,
the visible words are 2,0,1 instead of 2,2,1.
The separate version still works. Both traces are
preserved as a negative test.

### Turn placement into an operation

Hold the source program, observation roles and slot
order fixed. Count one site per listener stream.
Allow a source with no previous listening role to
host a stream if its last *possible* offer is at or
before the first listen. For each cut, count the
listeners that must already have started minus the
sites that could have stopped offering. Try to
attain the largest deficit as the exact number of
new sites. Verify against exhaustive assignments
and recover the repair layout from the same rule.
This is a static criterion, independent of current
data. Keep the earlier proof and host limits.

### Deadlines suffice

[pack](../../scripts/collective/flow_place.py) takes a
block, public masks of *possible* offers and a list
of streams. Start ready, reserve sites that already
listen and take at most one new stream per remaining
site. Include idle sites with last offer −1 and a
never-used stream with first contact at the end.

Match the earliest listen to the earliest available
last offer. If no eligible site remains, open one
new site. At the last such opening, all original
sites eligible at that cut have already been used.
So the prefix up to and including that stream is
short by exactly the total number of openings.
Including the rest of that deadline can only raise
the lower bound, which cannot exceed the feasible
solution. This proves the max deficit formula,
including the case with no openings. Sorting takes
O((s+k) log(s+k)) for s sites and k streams.
This is exact under the stated sharing contract.
Knowing more about holds could permit other sharing.

The [tests](../../test/test_collective_flow_place.py)
check all 6,240 deadline instances with 0–3 original
sites, last offers in {reserved,−1,0,1,2}, 0–3 streams
and first contacts at 0,1,2 against all injections.
They compare 150 timed programs against fresh sites
and replay the first 24. Attempt `language-horizon-11`
correctly rejected a test issuing an unordered step
before the quiet A had taken effect. Keep that step
ordered too. Attempt 12 passes. The repair generator
now uses the placement operation. Attempts 13–16
repeat the four partitions with the same outcomes.

### Choose connected cases

Compare folded and independent repair sites for the
eight-job path on both inputs. Keep a working and
a failing delay in the connected set if possible.
Measure the extra drain after passive observations.
Then compile two three-job repairs with the grant
register driving a common-duration three-bit lookup.
Include different functions, with fixed public tapes.
Also measure four bits at the current fixed duration
against unpadded and spatial alternatives. Record
the full register, private dates, raw and independent
pin costs. Check where offered timings break before
choosing controls. Same raw limits as above. Allow
up to 14 million chip edges in source-only pilots
under the [existing rules](collective-overlap.md#replay-decision)
and choose a replay separately. No RTL change.

### Put a table after arbitration

[on](../../scripts/collective/flow_route.py) injects
a program into a larger set of sites. On other sites,
silence and no listening leave ready sites ready.
An early hold may lapse on those same sites if the
program releases A. The [negative test](../../test/test_collective_flow_route.py)
rules out treating the untouched space as ordinary RAM.
`unmetered` removes questions from the meter while
preserving all votes. `handoff` appends an arbitrary
fixed-duration [register table](collective-core.md).
It assumes a ready/early register on the named sites.
It loads nothing, even when many inputs give the same
meter result.

`language-pin-plan-01` sweeps all 81 combinations
of delays 0,1,2 on the private TX and select lines
(fast ticks) and on the final sample marker and table
(slow ticks), for each eight-job input on shared sites.
For private delay zero, select ≤ 1, final skew ≤ 1
all 14 combinations work on each input. Another
four work only for the clean input. With private
delay one the grant wave can collapse to a single
first grant. At nominal other timings this yields
a wrong answer on the clean input and a **correct
answer with the wrong register** on the vetoed input.
Neither is a timing guarantee. Attempts 02 and 03
check composition and the exact delay examples.

Attempt 04 failed a preflight assertion requiring
the new drain positions at the very end. 05 found
the common marker at tick 57, after both of them.
06 checks the ordered union. The six four-bit cases
match the Lean emitter across 513,897 TX bits and
4,889,640 raw port ticks. The [suites](../../scripts/collective/flow_pins.py)
predict **18 sessions, 12,249,978 edges**. Run
`flow_drain flow_repair flow_controls flow_chain flow_tables`
in order with the source-only driver. Preserve the
active vote errors and both post-blank differences.

### A law for composing placements

[Place.Fits](../../Pinwheel/Collective/FlowPlace.lean)
permits an even larger class of edits. Keep the offers
and markers. On each site keep its original listening
program **strictly before** its last offer. It can
have listened many times already. `Fits.trace` gives
identical vote histories and per-site offer charges
on all five phases. `Fits.execute` computes every
final phase and hold charge from the old history
and the new local contacts. `deadline` certifies
the public cut test. `Fits.monitor` gives a direct
register for a placed history. Local `flow-proof-197`
and standard axioms. The finite greedy matcher is
checked separately from these theorems.

There is an exact rule for this static test on
a sequential composition. Align the length of
the prefixes. Check the prefix and suffix each
on their own. Then check the prefix controls
**only at sites offering in the suffix** for
equality before and after the edit. This last
condition is indispensable for `Fits`, though two
programs may agree on a given input without it.
At the repair boundary we deliberately violate it.
The suffix has different speakers because the
prefix has supplied new information. Compose the
*register* contracts there, not two claims of
unchanged histories.

### Can all the transmitters disappear as extra sites?

Try the full snapshot alphabet under the same
receiver rule. Put the two transmitters on
the last marker and the last data position.
The latter's final offer and first possible
inhibition would coincide. Check t = 0,1 too.
Aim for the exact minimum **total** number of
sites, keeping the stronger unmodified-source
result for separate sites. Count distinct offer
programs and the data that must reach each site.
Then use the same proof for the arbitrary-width
queue and grant register. Same bounds as before.

### Replay decision

All 18 source sessions at clean `10a83db1` agree
with the independent checks, including the damaged
registers. `language-pins-source-01`, 460.299 seconds.
Expect **12,249,978 edges** and trace
`bf7d90ca2e0b6192e58c29eae1b08cd7b11eaad8ba099fb958a48fc91e588e99`.
Run the same five suites in order. Allow up to
12.3 million edges on each of the two source
regenerations and on each of RTL and guard-03
functional gates, one replay, up to four processes
and the existing [comparison rules](collective-arbitration.md#replay-decision).
Require all source fields except run mode and
partitioning, then all RTL and gate fields. No
change to any model, circuit or test protocol.

### No extra sites

Yes. [Horizon.no_extra](../../Pinwheel/Collective/FlowFolded.lean)
proves the full alphabet, the fixed receiver contract
and exactly t+(t−1) sites (truncated subtraction).
The attained direct alphabet already requires this
many bits. For t = 0 this is an empty mathematical
program. At t = 1 the single site offers and listens
at A. In general the last A site supplies t variable
A bits. The last data site supplies t−1 variable B
bits and never speaks in the last slot. No other site
has variable offers. [The common column compiler](../../Pinwheel/Collective/FlowColumn.lean)
proves the result from offer deadlines for all t.
`flow-proof-198..199`, standard axioms.

This improves the total site count. It deliberately
uses recipients as two data sources. Keep the
separate-site version when the source roster must
survive, when the inputs already live elsewhere
or when measuring information crossing between
disjoint parties.

**Next question.** Are these two special roles
necessary? Fix every site's starting state,
listeners and markers. If we use the entire
alphabet, do two different sites have to be able
to change their offers in *each* nonfinal slot?
Count the variable sites by position, allowing
their identities to change over time.

### A sharp price for private offers

[Horizon.exhaustive, Covers.both and Covers.final](../../Pinwheel/Collective/FlowDrivers.lean)
settle the question. Keep a common group,
initial state and fixed listeners and markers
at **all** sites. Allow any private offers, any
dependence of those offers on the message and
the full feedback dynamics. At capacity all
snapshots must occur. Fix **any** public prefix
ending before a nonfinal slot. There are two
messages with that prefix, one with 00 next and
one with 11 next. Common votes and controls have
put all sites in identical states. Two distinct
sites must therefore change offers in this very
slot. Even changing many previous offers while
keeping the public prefix cannot replace either
edit. A blank and a last A after that blank's
own prefix force a change in the final slot too.

In particular, the sum over slots of the number
of sites with a variable offer is at least
**2t−1** for positive t. `jointBank` meets this
as well as both previous bounds. It uses only
binary choices on the two relevant lanes.
This counts variable fields in a scheduled
representation, not Shannon entropy or total
transport traffic. Local `flow-proof-200` checks
the lower bound with standard axioms.

### Test uniqueness at the limit

The lower bounds count choices. They may force
a particular logic too. For receivers starting
ready, ask whether attaining the full alphabet
on the minimum number of direct bits determines
*which bit each receiver computes*, up to
permutation. A separating pair after a prefix
of double votes should require a previously
untouched listener. Test which renewals and
which future contacts could erase the separation.
Handle unattained raw histories by proving the
right to use a counterfactual transcript first.
Keep the same proof limits. Retain the distinct
cases of redundant sites, non-ready inputs and
access to raw phases.

### A forced decision list

Start every receiver ready. Use the same length,
receiver controls and markers on every message.
Keep all the freedom of the capacity theorem for
the rest of the network. Now attain the bound with
an injective direct output register. The following
results apply even with redundant receivers.

1. [Rigid.Template.full](../../Pinwheel/Collective/FlowReplay.lean)
   permits testing **any** two t-slot words with
   distinct snapshots. They must end with different
   early bits somewhere. The actual words chosen by
   the transmitter could both be different from these.
   The same-snapshot lemma transports their early
   bits. Also, every possible prefix of length t−1
   must have a direct completion with a final A.
2. [Renewals](../../Pinwheel/Collective/FlowRenew.lean)
   are forced after the first slot. Keep A the whole
   time. A single first A against silence proves this.
   Keep B up to but excluding the last slot. Otherwise
   silence would erase the difference between a first B
   and no vote before the last A. At t ≥ 2 the last
   slot must release B. Some site must be able to take
   B in the penultimate slot even after total silence.
   It could never reach a direct state otherwise.
   The first markers have no effect on ready sites.
3. Thus [the decoder](../../Pinwheel/Collective/FlowFirstVote.lean)
   is a decision list. Scan once in order A₀,B₀,A₁,B₁,… .
   At the first vote the site listens to, return held
   for A or ready for B. With no such vote return ready.
   The final B can have no effect on this bit.
   This describes the **early bit** for arbitrary test
   words. Direct output still needs the actual final
   release. A prefix of double votes can now silence
   every site which has ever listened.

`flow-proof-201..204`, standard axioms. The two
coverage proofs share one finite counting lemma.

### At minimum width the decoder is unique

**[Rigid.Template.rigidity](../../Pinwheel/Collective/FlowCriterion.lean).**
Keep the hypotheses above and use exactly t+(t−1)
direct receiver bits, with truncated subtraction.
The roles are fixed up to permutation. Regardless
of the networks making the offers, the actual output
on each message must be the following vector.

| Position | Direct bit, 1 means ready | Mandatory listening | Freedom left |
| --- | --- | --- | --- |
| Aⱼ for 0 ≤ j < t | ¬Aⱼ | first at j, hear A there, never A later | B at j or later |
| Bⱼ for 0 ≤ j < t−1 | Bⱼ ∨ no later A | first at j, hear B alone there, then all later A, no other B before the end | B at the final slot |

The last column lists optional listener choices.
These can affect charges and physical phases.
With the forced marker schedule this table is
also a sufficient static test for the **receiver**
when final B is silent. `Rigid.criterion` proves
both directions. Producing the required public
votes is a separate source and wiring obligation.
The folded installation establishes attainability.

[The probes](../../Pinwheel/Collective/FlowProbes.lean)
give a short way to understand the rigidity.

* Begin with j double votes. All sites that have
  listened so far are committed. Change the next
  A with B absent, then offer A alone at every
  remaining position. Some site had to listen to
  A for the first time at j, and must never hear
  A later. Otherwise the suffix erases the difference.
* Keep that A present and vary B. Commit via a
  later A. Only a B-only first listener at j can
  distinguish these two cases. There must be one
  for every nonfinal j.
* [These first events](../../Pinwheel/Collective/FlowFirstRoles.lean)
  already exhaust every site at minimum width.
  Now put a single later A at any chosen k.
  That same B listener must hear A at k. Insert
  B at every intervening position before a final
  A. The listener must ignore those Bs, or the
  missing B at j gets overwritten.
* [Recover the output](../../Pinwheel/Collective/FlowUnique.lean)
  by scanning for the first contact. Optional
  listener bits cannot change the result.

For t ≥ 1, counting the free binary choices in the
table gives `4 · (2t−1)! · 2^(t(t+1)/2 + t−1)`
labeled control schedules. The factor four is
the irrelevant initial marker. Each schedule
has a unique role assignment. At least
**t + t(t+1)/2 − 1** receiver listening bits
must be enabled. The sparse construction uses
exactly this many. These counts are pencil
consequences of the classification. The criterion,
rigidity and direct closure are Lean results
(`flow-proof-205..208`, standard axioms).
Vary the initial phases, supply input-dependent
listen masks or accept late holds as output and
these conclusions need a new argument.

**Executable check to run after the pin replay.**
Build a static classifier for this boundary,
then compare it to the independent phase machine
for all labeled profiles of one and two slots.
Check the count at three slots by grouping
permutations and exploiting listener symmetries
if useful. Test folded full-alphabet writes,
a redundant receiver and representative timing
counterexamples. Use the same bounded partitions.
No further connected replay assumed.

### From private reports to grants

[Repair.retry_iff](../../Pinwheel/Collective/FlowQueue.lean)
gives the predicate at each job j directly. At
least one reporter i ≥ j vetoed it, or no mark
at a strictly later position confirmed it.
The extra controller stays ready. The first
part takes n+1 slots and co-locates each reporter
by the deadline rule. Even the controller is a
special case of that rule, with its first listen
just outside the frame.

[The priority pass](../../Pinwheel/Collective/FlowGrant.lean)
does two things with the same n votes. Earlier
winners silence their later conflicts. Each
vote is already the answer for that job. When
the pass ends the full register is exactly the
set of winners. The selected observation can
be taken while this is happening.

[Repair.moved and sample](../../Pinwheel/Collective/FlowRepair.lean)
put both passes together. They apply for every
private conflict row and every input under the
reporter rule. No symmetry assumption is needed
for the ordered decision. There are n+1 sites
and 2n+1 slots. The [readout](../../Pinwheel/Collective/FlowListen.lean)
can now select A, B or their conjunction. It
keeps the finished register available to another
stage. Its device conclusion requires the given
pin timing, clear, still, counter and policy
hypotheses. These Lean results in
`flow-proof-209..213` use the standard axioms.
They do not establish the clocks or wire delays.

### Preserve the interrupted replay

At 20:38 UTC, `language-pins-01` at clean
`c3f56363` has all five RTL reports, hash
`4a9cb4bac4fe61d421155f336de4305d04c579a99c43787aab5478279a905a08`.
The first three gate reports match (nine
sessions, 894,531 edges). Execution stopped
during the chain suite. Its last partial
partition was `gates/duplex-flow-chain-1-0`.
There is no passing receipt. Keep the entire
attempt, including the partial binaries.

Repeat once as `language-pins-02` with the
same five suites, unchanged inputs and limits
from the [replay decision](#replay-decision).
Use a fresh run of both models. The prior
run lacks the completed receipt needed by
`--against-rtl`. Check all completed reports
against the interrupted attempt as well.

### Route a calculation into a larger register

An address assigns each installed site either a role or
nothing. Each used role must occur. Mark unused sites
ready on both sides of the interface. Then
[Route.covers.realizes](../../Pinwheel/Collective/FlowRoute.lean)
lifts the whole report. The public answers and length
are unchanged. Copy each role's two charges to the sites
assigned to it. The others pay zero active charges.
All sites still have upload and drain costs. The proof
combines two earlier operations, copying and passive
listening. A recipient with no role listens to nothing.
A held outsider does not satisfy this contract.

Route before or after concatenating two stages.
Route twice by following the addresses once, stopping
on the first missing role. This gives identical code,
registers and prices, including for repeated roles.
Covering the first register and then the second covers
their composite. These identities let a library author
name local sites without fixing their installation.

[Chain.after](../../Pinwheel/Collective/FlowChain.lean)
uses the rule with an arbitrary preceding calculation.
Give it a direct register x and a map f. It applies f,
probes bit i, and leaves f(x) where x was. It assumes
no extra initial load. The guard-03 device corollary
for the queue has the same environment hypotheses as
the repair sample. At three bits the first seven slots
grant jobs, 1,920 evaluate the table and ten report
one bit, using slot 1,931 counting from zero.
`flow-proof-214..215` check these conclusions.

**Check the cost at the interface.** Prove when the
public TX strings are independent of the distributed
inputs as well as the table and selected bit. Test
equality of every TX bit with an independent emission
from Lean for the queue and the chain. The priority
row and vetoes for site i should be usable without
learning any other row. Keep the table itself public
to the offline compiler. Same small-run limits.

### Each owner can prepare their own TX

[Private.fixed](../../Pinwheel/Collective/FlowPrivate.lean)
determines all four public strings from n, including
the selected-slot mask and policy. Keep both sides
for n slots, A alone for one, both for n, then repeat
ABBBA for the table and the observation. This fixes
the public *commands*. The actual votes, counts,
hits and completion dates still depend on the data.

`Private.separated` computes the logical site upload
from the public table and bit, the role and just
that role's inputs. The marks suffice at the
controller. Reporter i only needs its own vetoes
through i and conflicts before i. The frame
projection distributes over concatenation. Append
the reset and guard interval once at the end.
`flow-proof-216`, standard axioms. This is a
locality statement. It gives no confidentiality
for inputs on an observable bus.

### What must be communicated to decide just the last job?

Use n earlier jobs and a final observer at position
n in the **same repair program**. Give the decoder
the observer's veto and conflict rows and the marks
for free. What fixed binary summary of the other
inputs suffices to obtain just this last grant?
Allow the summary to depend on every earlier row,
including its vetoes. Compare this to a single
batch of simultaneous OR messages and to interactive
choices with local processors. Do not use a parity
lower bound for an output that need only tell us
about one grant.

The observer can raise vetoes for *any* earlier
subset and itself. One conflict asks for the
complement of one earlier grant. Try classifying
the earlier machines up to all continuations of
this kind. In particular, a standing veto can force
a grant, making some edges invisible. Does the
number of required summary bits fall below one
bit per veto position plus one per edge? Look for
a compositional count and a way of actually
compiling rows from the classes. Use the small
comparison limits. Conduct executable checks after
the active replay.

Follow this question, and the possibility of
eliminating entire passes, in
[What information survives a priority pass?](collective-priority.md).

## When is the boundary itself programmable?

The [first-silence test](collective-silence.md)
found a useful instruction for the same register as
the priority pass. It takes three slots to recover
the helper on an unrestricted register of two or
more jobs. It can load and retire other jobs for
free *within those three slots*. Let us turn the
boundary conditions into a usable interface.

* Package a stage as a word, its two representations,
  its mathematical function, a length and a proof
  for every input instance. Can earlier stages be
  joined without unfolding their implementations?
  Carry an optional selected observation through
  both kinds of join and keep the costs executable.
  Test this on the queue, choice, calendars, and the
  fixed-rhythm tables.
* Fix the next program before learning any results.
  It may use only the entering register. Which
  functions of a **history** can it realize?
  For direct inputs, try proving that equality of
  registers is the only obstruction, at a common
  duration depending only on width. Count code
  loading and table construction separately.
* When the output has a richer phase, two histories
  can be separated in isolation. Does this mean
  we can read **all** the phases in one run?
  A too-early marker can erase the difference at 4
  and 5. A late vote with no A renewal can conflate
  5 with a late hold. Try to preserve all distinctions
  at once with scratch sites, using the same split
  layout. If this works it gives a stronger
  criterion covering arbitrary phase inputs.
* Use the same [limits](#comparison-contract).
  Write down the simplifying assumptions, failed
  sequences and counterexamples. Reuse the active
  replay for identical words. Decide separately
  before any further connected runs.

### The price of an adapter

[Stage](../../Pinwheel/Collective/FlowStage.lean)
takes five parameters. For an installation g, two
representations I and J, a function f and a length m,
give a fixed list of actions, a length proof and
`Moves g (I x) code (J (f x))` for every x. This is
a way to state a contract. It adds no wire operations.
The function f can be used for explanation or testing.
Nothing evaluates f on a host during the word.

* `thenDo` expects its input exactly where the previous
  stage promises output. Compose functions and add
  lengths. `bill_then` evaluates both reports, including
  every vote and the per-site charges, at the correct
  arguments. Each guard needs at most the sum of the
  lengths during execution. Budget the tail once.
* `route` embeds into a larger installation. The result
  and prices obey the [address rules](#route-a-calculation-into-a-larger-register).
* `Sees` tracks a selected vote by its index and side.
  When adding code before it add that code's length to
  its index and precompose the observed function.
  Appending more code leaves it alone. The detector is
  still separate. `Sees` does not put that vote in the
  next register.
* `zero` is the test for a free conversion between
  representations. Exactly when I(x) = J(f(x)) for
  every possible x, `view` can do it with no code.

**When can some amount of time do the conversion?**
Let h range over histories. Let k(h) be the n-bit direct
register after the prefix, f(h) the desired n-bit direct
register. Fix the next code independently of h. It can
use those sites, their holds and subsequent votes. No
other way of consulting h. Then

    a continuation exists  ⇔  k(h) = k(h′) implies f(h) = f(h′).

The necessity covers any length and arbitrary intermediate
timing inside a stage. Even a selected vote inside it is
identical on equal inputs. The sufficiency direction
has **the same length for all f and k at a given width**.
Use one row per possible k, taking f from any history
with that value. Fill unused rows arbitrarily.
[Adapter.compile](../../Pinwheel/Collective/FlowAdapter.lean)
does this for a supplied enumeration, choosing the first
match. `fixed` and `possible` also work for unbounded
history types by choice. Apply the existing fixed ABBBA
table, with no additional site. The bound is
5 × Periodic.limit n. For n ≥ 2 that is 120(n−1)2ⁿ.
It is **not** a latency recommendation.

For example, the same grants can result from no other
requests or from many defeated competitors. A function
of those grants is available. Counting the defeated
competitors generally is not. A job whose private future
orders still encode its request has another input channel.
The criterion also excludes a handoff that depends on
raw phase, terminal RX, remaining credits, drain dates or
separate storage. Existing work on these interfaces has
different tests. `flow-proof-234..235`, standard axioms.

## Both replays preserve the handoff and the failures

`language-pins-02` at clean `e4c04b6a` finished in
5,912.142 seconds. The five suites and commands
are in the [replay decision](#replay-decision) and
the [driver](../../scripts/check-collective.py).
All 18 records agree individually with the source
pilot except for run mode and partitioning. Every
RTL report matches its gate file byte for byte.
All 18 RTL and the nine completed gate cases from
the interrupted run agree too. 12,249,978 chip
edges per model. Same trace as the pilot. Both
report hashes are
`4a9cb4bac4fe61d421155f336de4305d04c579a99c43787aab5478279a905a08`.
The independent model predicts the entire execution
before the comparison. No hardware exercised.

| Schedule | Slots | Sites | Devices | Nets | TX bits | Commands | Service | Wall |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Two votes | 2 | 2 | 12 | 7 | 126 | 68 | 16,684 | 1,983 |
| With direct record | 2 | 5 | 21 | 10 | 213 | 116 | 28,453 | 1,983 |
| Repair with separate receivers | 17 | 17 | 57 | 22 | 2,916 | 346 | 84,953 | 2,339 |
| Repair using the reporters | 17 | 9 | 33 | 14 | 1,724 | 202 | 49,601 | 2,339 |
| Three jobs and lookup | 1,937 | 4 | 18 | 9 | 102,739 | 1,702 | 421,826 | 56,099 |
| Four-bit slice | 23 | 24 | 78 | 29 | 5,237 | 499 | 122,582 | 2,507 |
| Duo | 205 | 4 | 18 | 9 | 10,943 | 266 | 65,698 | 7,603 |
| Trio | 314 | 4 | 18 | 9 | 16,720 | 357 | 88,266 | 10,655 |
| Binary | 1,161 | 4 | 18 | 9 | 61,611 | 1,059 | 262,362 | 34,371 |
| Periodic | 2,135 | 4 | 18 | 9 | 113,233 | 1,868 | 462,994 | 61,643 |
| Padded periodic | 5,775 | 4 | 18 | 9 | 306,153 | 4,882 | 1,210,466 | 163,563 |

[Installation](../../scripts/collective/duplex_install.py)
uses two words and one host port per device.
Service sums transaction ticks at each port's
own clock. Wall is cold slow ticks with concurrent
ports and 2:1 clocks. One RX bit. Neither the
shortest wire word nor the fewest devices minimize
all costs together. E.g. Duo takes over three times
as long as the slice but needs much less service.
The four-bit table is a comparison on one function,
input and output bit.

* One edited veto payload bit reverses all eight
  grants, 170 to 85, in both placements. One
  private fast tick late collapses both to the
  same grant wave. Both RX bits read zero, the
  right answer on the second case. Tapping a
  direct record separately changes drain ticks
  45 and 48 even with matching votes.
* In the three-job computation both inputs yield
  two winners. The lookup sees **6 and 5**, giving
  3 and 6 and reporting the low bit. It would be
  impossible to choose this bit from the earlier
  count. Change the table and probe at the same
  duration and the second team yields 4, reporting
  bit 2. No host read between computations. A host
  that already knew every row could do all of this
  locally in a few operations.
