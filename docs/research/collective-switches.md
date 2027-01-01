# What does it cost to control a register from a shared wire?

Start at `55ac48de` with the
[phase register](collective-self.md#program-to-one-reply).
Keep an unknown live phase i throughout the conversation.
Give each other party a private Boolean condition. The
**OR** of the conditions should select a transformation f
of the register, otherwise leave it alone. Every actor runs
a fixed program. The phase and the conditions can be
chosen independently. There is no polling of the phase by
the voters.

Let a control edit be one change at one possible test in
the whole word. At that test the shared controls can veto
the gate B or force the feedback Y. Without any edits the
operator is the identity. In the other word the program
takes effect. Charge physical TX copies and source ports
as well as distinguishing the changed positions.

## Sharp prediction before search

On N positive phases with zero free, try **all**
transformations f, including noninjective ones.
Write s for the size of its support, the number of i
with f(i) ≠ i. Aim for all of these at once.

* s changed positions, one control bit each. Both B
  and Y are available. Only added pulls toward low
  are permitted in the active version.
* No more than 2s frames. Identical frame counts.
* Starting in i, the same number of missed hits
  [f(i)<i] on **both** programs. This is least possible
  even if the two programs are otherwise unrelated.

The last condition says the change of bill is independent
of the decision. It can still reveal the initial state.

### Moves that distinguish one input

For each nonfixed source, do its target first. On a path
this leaves the source undisturbed until its move. The
destination may already hold others. Once settled, no
shared move can be allowed to pick up a settled input.

1. To go from i up to j, open all phases and force j.
   One optional B veto at i determines whether to jump.
   Cost one frame and no misses.
2. To go down, shut i on both programs and force nothing.
   Next open all phases and force i. Add a single
   optional Y veto at j. That earlier force now captures
   the off state instead. Two frames, one miss.
3. In a nontrivial cycle send the largest x down to
   zero on both programs. Use the moves above in
   predecessor order, starting with the necessarily
   upward move into x. Finally close zero, force x
   and optionally force f(x), which must be earlier.
   This extra frame is paid for by the first upward
   move. The bill of x is already exact.

Try induction deleting one leaf, solving the rest
first, and only then doing the leaf move. If there
are no leaves, delete a fixed point or open a cycle.
One way to handle multiple cycles is to strip off just
the predecessor chain using no additional scratch.
Once the hole has arrived at f(x) the chain can close.
Every remaining target should be inside the residual
set. Stationary points outside the active domain must
be protected.

### Why s edits might be essential

Align the programs by time. Assign each changed input
to the **first test** where the two outgoing decisions
from that input differ. The input state must be the same
until this test. If two labels were both assigned here,
they were both eligible. Both cannot be accepted by
the identity word, since that would merge them.
Neither can be left waiting by it together, since
all later tests would be common including the first
force. Can one be accepted and one rejected? Test
which of the cases self, forced and waiting can
actually flip under one physical edit. Seek a lower
bound even with arbitrary surrounding programs, word
length, misses and changes of polarity. Include the
case of a completely fresh pair of controls.

### Composition

A variable sequence of these choices would give
an adaptive finite-state program on the bus. Try
making the missed credit count independent of the
state too. A tax of one per label seems sufficient
for any one transformation by giving every other
label just one extra miss. Find when the price of
such a guarantee is irreducible. In particular
a single unknown bit copied into several slots
has a different cost from a one-clock broadcast.

Demonstrate a useful computation where successive
participants can modify the **same** stored state.
Compare identity to a change that moves almost every
input. Test a permutation with endpoints on opposite
sides of an empty interval and a function with a
large fiber. Keep any disagreement with pin histories
or the lower bound.

## Scope

Under the [local limits](collective-protocols.md#initial-allocation)
start with Lean, an executable compiler and independent
small raw-clock and shortest-word checks. At most one
thread for searches, 30 minutes, 1.9 million live
states per partition, 100 million elementary transitions
or raw guard clocks. Count ports, program uploads,
unchanged symbols and installation in any replay.
Stage new source and digital cases after the host checks.
Keep the separate proof and physical boundaries.

### A factorization before the proof

The frame may itself be a product of K maps in
increasing order. At position j act **only on the
pair {⊥,j}**. Closed sends both to ⊥, forced sends
both to j, ordinary open is identity. Positions later
than j are still waiting for their own turn. Any
earlier active position represents a settled hit.
Try to prove this equality for all states, including
off, and then price edits by a more general rule.

For arbitrary transformations F,G let D(F,G) be the
set of distinct values F(x) such that F(x) ≠ G(x).
Expect D(F,G) ⊆ D(F,H) ∪ D(H,G), and applying any
common function before or after cannot increase
its size. Changing one elementary action should give
size at most one. This would include changes of both
controls at one test, going in either direction, and
already merged outputs. It should also supply a
lower bound on testing the answer using a conditional
phase permutation.

## The lower bound holds

[Switch.decompose](../../Pinwheel/Collective/SwitchAtoms.lean)
proves the exact product over a frame. On the one
pair {⊥,j} we have three options. The two resets
overwrite each other and preserve the reset when
repeated. The third action is identity. Changing one
choice can affect both starting states of the pair
only if both used to end at the same state. There
is **one** witness for all affected old answers.

[Cover.seq](../../Pinwheel/Collective/SwitchPrice.lean)
composes witness lists. For each input, either
the first operations disagree, in which case
apply the old tail to an old witness, or they
agree, in which case use a witness from the tail.
[Switch.cost and lower](../../Pinwheel/Collective/SwitchLower.lean)
bound the number of distinct affected old answers
by the number of changed positions along the
aligned word. In particular identity to f requires
at least s. This argument allows arbitrary edits,
arbitrary length, mergers and different bills. The
witnesses concern **phase**. Distinguishing two
outputs solely through their charge changes the
problem. Checked in `switch-proof-01..03`.

### Constructive pieces

[Control](../../Pinwheel/Collective/SwitchControl.lean)
formalizes passive edits with at most one changed
control at a test. The budget composes by addition.
[Move](../../Pinwheel/Collective/SwitchMove.lean)
and [Park](../../Pinwheel/Collective/SwitchPark.lean)
verify the individual moves and the two ends of the
cycle. [Task](../../Pinwheel/Collective/SwitchTask.lean)
checks leaf removal and the remaining permutation.
`switch-proof-04..07`. The closing argument still
has to account for every parked state at once.
