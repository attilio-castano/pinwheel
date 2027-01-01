# What does a public pulse compute?

Consolidation study at `a5b3712e`, 2027-01-01.
Use the [interaction language](collective-language.md)
and its resource limits. Keep one proof thread while
the fleet is running. No new physical tests here.

## A test in both directions

Suppose there are n independent owners, each with
a local input. Allow several sites to belong to
the same owner. Public wiring, timing, markers and
final decoding are fixed. Each site can only use
its owner's input and the public past.

One public OR of private answers is a test for
membership in a product of sets. Silence means
everyone passed their local test. With Boolean
inputs this is a subcube, or the empty set.
Compare [adaptive AND protocols](collective-compatibility.md#comparisons)
and the [subcube decision trees of Chugh, Podder
and Sanyal](https://drops.dagstuhl.de/storage/00lipics/lipics-vol284-fsttcs2023/LIPIcs.FSTTCS.2023.27/LIPIcs.FSTTCS.2023.27.pdf#page=7).
The goal is a correspondence with the actual
primitives and costs, without priority claims.

* Can any t-slot split program returning a bit
  decoded from the public answers be simulated by
  at most 2t adaptive product questions? Include
  local state and arbitrary feedback. What if
  each person wants a local output instead?
* Can we compile **any** depth d adaptive program
  of these questions into one preloaded schedule?
  Try just A and permanent holds, two slots per
  question plus a final read. Bound the number
  of sites and the replication of each private
  input. The board must resolve the dependency
  across every branch, without control decisions
  from the host.

Try extending a candidate path to a whole leaf.
At each depth only replicas with the correct
prefix should remain available. Let them answer
the question that their path predicts. If anyone
speaks, withdraw every replica predicting silence.
In the second slot ask whether anybody still
predicts silence. A positive answer withdraws
everybody predicting a pulse. This may avoid
needing a temporary speaker for each level.

## Tests of the correspondence

1. For parity, find a path where every public
   question fixes at most one new input. Can a
   local output or extra helpers evade this?
2. For an addressed result, compare the dependence
   on payload size with the cost of preloading
   all answers and with an adaptive conversation.
   Seek a case where the branch itself is
   distributed and even the owner of the answer
   is unknown when the packets are prepared.
3. Look for useful specializations that avoid
   the worst-case replication. An instruction
   set should make these bounds visible. Do not
   turn an upper bound with enormous width into
   a hardware recommendation.

Use independent finite examples where helpful
after the active workload. Preserve both timing
and width in comparisons and keep uncharged
internal computation visible. Record the shared
question count apart from the clock and upload
costs. An arbitrary decoder of public answers is
a stronger observer than the one-bit RX meter.

## From the program to the questions

[Question.transcript](../../Pinwheel/Collective/FlowQuestion.lean)
takes any fixed number t of split actions. Initial
state, offers and listening masks at each site may
depend on its owner's arbitrary private value.
Renewal markers are public. Given the past answers,
simulate each site's state locally. Ask who would
offer at A and who at B, **both from this state**.
Feed the two answers to the local simulation. Thus
2t product questions suffice to recover the entire
word, even through unordered contacts.

[Heard.replicate](../../Pinwheel/Collective/FlowOwners.lean)
combines arbitrarily many site answers from one
owner. `reconstruct` recovers the local final
phase and both bills from the public word and
that private value. The permission to read a
participant's own dates is therefore covered.
Sharing all private dates would be an additional
communication channel.

[fix_path](../../Pinwheel/Collective/FlowRestriction.lean)
constructs a large region of **identical**
transcripts. Keep some owners fixed and all others
completely free. If any compatible assignment can
make the next answer positive, fix one owner
witnessing it to that value. Otherwise silence
already holds throughout the region. At most
one new owner is fixed per question. On this
region any private output depends at most on its
own input.

Two consequences for independent bits.

* [Parity](../../Pinwheel/Collective/FlowParity.lean)
  costs at least n questions even with arbitrary
  adaptive queries. Simply reading each bit
  achieves n in this model.
* Whenever toggling **each** bit always changes
  a **different** owner's output, n are still
  necessary. For example rotating a register
  by one place at width greater than one takes
  at least ⌈n/2⌉ split slots. This holds when
  recipients need only learn their own answer.

These are bounds on shared decisions with
unrestricted local processing. They charge every
question including silence. The guards may impose
stricter bounds. Builds `flow-proof-46..49`.

**A test of the difference.** Suppose everyone
wants to keep their bit on a positive answer
but flip it on silence. The source is any set
of data bits. Try a three-slot construction with
one temporary site. The first late vote holds
all ready bits and the temporary site on B if
any source is ready. Old zeros renew at 5. The
temporary site offers on B if still ready, with
the A marker removed. The old zeros should now
fall onto B exactly when the first vote was
negative. Have any free site vote on A, listen
only at data sites and release B. If there are
no free sites it is already correct to release
everything. Can the temporary bit be returned
ready and reused? Which transformations of the
global polarity can this realize?

The [three-slot test](collective-polarity.md)
succeeds and yields a different way to compute
while retaining all the original information.
