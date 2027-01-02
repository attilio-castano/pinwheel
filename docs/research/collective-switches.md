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

## Exact cost and a real observer

[Switch.optimal](../../Pinwheel/Collective/SwitchOptimal.lean)
proves the full prediction. This includes constant
functions and all noninvertible tables. Here N is
the number of named positive phases, g can also
target other positive phases within the register,
and s is the number of changed inputs in the named
domain. The same result works if some positive
phases are deliberately protected.

1. Remove leaves as above, compiling them **after**
   their targets. Once every source is a target the
   remainder really is a permutation.
2. Park the largest x in zero. Start the cycle with
   its predecessor, saving at least one frame.
   [Trim](../../Pinwheel/Collective/SwitchTrim.lean)
   compiles every path escaping the residual set.
   It leaves all remaining cycles and the scratch
   alone. No target already placed can occur in
   those cycles, by injectivity on the permutation.
3. [Close](../../Pinwheel/Collective/SwitchLoop.lean)
   the cycle with f(x) earlier than x and compile
   the remaining cycles. The saved frame pays
   exactly for closing. The charge of every input
   on **both** schedules equals the unavoidable
   charge for the active one.

The lower and upper bounds agree on edits. This
does not say the length bound 2s is optimal.

[Voters](../../Pinwheel/Collective/SwitchVoters.lean)
proves the meaning of a list of private votes.
Each voter who wants the operation sinks the
indicated B or Y bit at every edit. Other voters
release there. No position edits both. `Choice.reply`
takes this vote, the raw mask condition on a
running Ready guard, an initialization frame and
two drain periods. A **single common decoder**
recovers the selected output and the minimum charge.
A changed control bit counts once in the joint
mask. If 30 voters express the same yes this can
mean 30 local bits. All the intervening slots must
also be served.

`switch-proof-08..12` checked the construction.
The execution statement concerns the observer.
It requires external control waveforms and enough
credits. There is no assertion about capacitance,
reliable clocks or a real 30-way bus.

## Packing and running the edits

Compile to a sequence of visits (position, idle action,
active action). Append an ordinary open test at every
skipped position. Pack consecutive visits in the same
frame exactly when their indices increase strictly.
A combined frame simply skips a suffix and prefix of
identities. Check **both** accumulated bills again,
since omitting a boundary with an input at ⊥ would
be observable. Here packing across whole moves or the
restored scratch should find no input at ⊥.

For up to five labels check every function on every
start and both choices against an independent raw-clock
calculation. Extend the frame model to six labels.
Stress both extremes of a full byte, including reverse,
cyclic shifts, a merger and a table with many separate
two-cycles. Check composition by having several private
teams control successive rotations and read the total
modulo the panel size. Count *all* positions and TX
copies, including initialization, masks, voters and
any subdivisions. A single selected function can
cost much more than reading its table at a known
address. The distinctive case is when the address
itself is an evolving private result.

Use the [self-clock](collective-self.md#scope)
bounds for each check here and the switch scope
above. Compare the packed length with the uncompressed
one and the lower bound from distinctness of the
answer. Reserve a subsequent search for shorter words.

### Pin predictions before the pilots

Use a four-clock TX cell for each test. The common
gate source primes the observer with one closed
position before the real program. Tie its two pads
together. At W=4 with one common clock the LOW and
boundary sink, the HIGH is programmable. Pay one
additional single-bit TX to keep B closed through
the last two intermediate ticks after that clock
source finishes. At W=2 sample LOW and HIGH on
alternating guard edges. Use the other pad to
mask just HIGH. The boundary, waiting LOW and
idle then release. This should make it possible
to concatenate fresh TX sources even mid-program.
Their port connections are present throughout.
Use one observer with no copies.

* `switch_small switch_controls switch_teams` try
  a swap, collapse, independent address changes,
  three simultaneous subdivisions of the TX word,
  and eight voters in four teams. At W=4 allow
  one tick extra delay on feedback or the veto
  sources. Expect the W=2 move 2 to 1 instead to
  reach 3 silently if the pulse returns a full
  observer tick late. Charge up to one million
  chip edges in the source pilot including cold loads.
* `switch_byte` takes the phase register with both
  durations at 256. Add one modulo 256 upon approval.
  Predict 257 packed sweeps with just 256 vote edits.
  Both the identity and increment must miss once
  starting in 256. This tests the seam at **65,535**
  TX bits and the earliest possible stop after wrap.
  Allow 5.6 million source edges over the two runs.
  The long feed is an intentional stress case.

Require simultaneous source runs with independent
host scripts. Check every TX enable during the stream
and afterwards, pre-edge tests, guard feedback, BUSY
and packet contents. Within each pair require identical
response packets even if the BUSY dates change.
For the two-rate model charge the slow boot length
then aligned 2:1 service. This assumes coordinated
clock origins. A passed pilot will still require
separate replay selection.

## All common bills

[Switch.prices_iff](../../Pinwheel/Collective/SwitchBalance.lean)
gives a tight characterization. List the positive
inputs in increasing order. Prescribe the same
bill δ(i) for input i on both settings. Then

    δ(i) ≥ [f(i)<i]    for every i

is necessary and sufficient, even requiring **exactly
s edits**. On both programs put the new
[staggered waits](collective-self.md#the-cost-of-prescribing-delays)
first. They take 1+Σ(δ(i)−[f(i)<i]) frames. Then
use at most 2s frames for the actual transformation.
Local check `switch-proof-18`. For the minimum bill
omit the initial frame. For a state-independent bill
use δ=1 everywhere. This may increase the transmitted
length considerably. It costs zero extra voter edits.
It gives no secrecy for intermediate pulses.

### What composes

Try a semantic description on a domain of positive
phases. Forget differences in the number of ordinary
frames only after pricing them. Keep each program's
exact output function f and missed periods δ.
The relative displacement measured in positions is

    D(i) = K δ(i) + f(i) − i.

It should be nonnegative and additive along a path.
Thus on the periodic copies of the live positions,
**every** function commuting with translation by K
and moving only forward ought to be realizable.
There is no monotonicity requirement between different
addresses. Check this statement and faithfulness
against actual stop times. A useful converse to test
is whether reversible functions have an inverse up
to a common delay, even when the bills differ.
Relate a program, followed by an independently voted
inverse, to an observable equality test.

For sequences of voted calls on a common domain,
seek a Lean statement from the finite tables to a
single physical reply. Price the number of frames,
public edits, state-independent credit budget,
number of voters, and time allocated for the final
drain. Use the existing host limits and fresh proof
targets. Any additional searches or pin runners
will be specified separately.

## Exact action on a periodic timeline

Keep the positive phases 1,…,n, delete zero and
repeat with period K=n+1. Associate to input i
returning j with r misses the following action.

    F(i + uK) = j + (r+u)K      for all u ≥ 0.

[Switch.forward_iff](../../Pinwheel/Collective/SwitchForward.lean)
proves the characterization. The functions on these
positions realized by a single finite word are **all**
the functions satisfying

    F(t) ≥ t
    F(t+K) = F(t)+K.

Indeed the first inequality on fundamental inputs is
precisely the bill constraint. Compile the remainder
and quotient of F(i) with `prices_iff`. Even an
independently selected table is possible with the
minimum public edits. Lean uses natural-number functions
whose values on deleted multiples of K are ignored.
This is an unbounded word and credit theorem.

For example at K=4 take i=1,2,3 to 3,2,5 respectively
and extend periodically. This swaps the order of
the first two outputs and charges only input 3 a
period. The phase of the third answer equals that
of the second. They can have the same future in
the register and still be distinguished when it
finishes.

[Switch.Acts.seq](../../Pinwheel/Collective/SwitchForward.lean)
composes these functions literally. The duration
of each additional program is still charged separately.
[Switch.word_action, Acts.unique and Acts.date](../../Pinwheel/Collective/SwitchDate.lean)
show that a word returning live answers determines
one such action on the retained positions. At the
guard, under the installed execution and mask premises,
the stop is exactly

    T + W F(i) + HIGH + 3.

Here T includes the initialization and all ordinary
sweeps, and HIGH counts actual ticks. Different actions
on live positions must differ in an observable normalized
date on some initial phase. The required clock
resolution still matters. Local checks
`switch-proof-19..20`.

### Which programs can undo themselves?

Allow an inverse to leave a common delay b periods.
Let g send input i to its final phase and δ(i)
be its missed periods. Then there is a two-sided
inverse up to that delay exactly when

1. g is a permutation,
2. b ≥ δ(i) + [g(i)>i] for every i.

[Return](../../Pinwheel/Collective/SwitchReturn.lean)
constructs the inverse. From phase g(i) send the
result back to i with b−δ(i) more misses. There is
enough time precisely when the displayed bound
holds. [Switch.undo_iff](../../Pinwheel/Collective/SwitchInverse.lean)
also derives the necessity from a **one-sided**
undo. If two phases have already merged, later
words see the same phase and add the same
number of periods to either input. Even if the two
dates were distinct, no common return word can
recover their two different phases.

Thus for a permutation with minimum bills, an
ordinary inverse with minimum bills pays a total
one period on moved inputs, zero on stationary
ones. Adding a further period just to those fixed
inputs makes the delay uniform. This is a test
for reversibility **inside** the phase register.
Timing the terminal BUSY edge and using the
answer externally offers another interface.
Local checks `switch-proof-21..22`. These results
price common delay and existence, leaving the
length of the shortest inverse program open.

## Executable checks

`switch-test-01` passed five tests at `3f4ab3d4`.
[The compiler](../../scripts/collective/switches.py)
and [raw simulator](../../scripts/collective/switch_raw.py)
agree on every starting phase of every table through
five labels, with both choices. The tests use immediate
feedback at W=2 and one tick late at W=4. The frame
and edit tests cover every table through six labels.
The explicit byte cases are rotations by 1, −1 and
128, the constant 19 and order reversal. All starting
phases were checked in the frame model and four starts
per byte case in raw time. The four-team sum, varying
one and two voters, and the late-feedback error behaved
as predicted. These tests target the emitted sweeps.
The Lean existence bound uses uncompressed words.

Run from the checkout with
`python3.12 -B -m unittest test.test_collective_switches`.
See also the separate [TX schedule](../../scripts/collective/switch_pins.py).

## A residual pulse at startup

`switch-source-01` at `6b787c0e` passed the twelve
small cases, then failed during the delay controls.
The raw simulator predicted a BUSY fall at 422
after installation, and the guard finished at
**402** with accepted packets. Keep the log,
reports and six full traces. `switch-diagnosis-01`
initially misassigned the vote wire to B in the
trace inspection. The corrected
`switch-diagnosis-02` matched every raw sample
in the inspected interval 330..429 with one
tick of feedback delay, zero veto delay and
the vote on Y. The initial LOW is still sinking at
349. It returns at the first open test at 350.
In `switch-diagnosis-03`, adding just that returned
low to the prediction reproduced every open test
and drive. The hit offsets are **0,16,32,48**
instead of 8,36,52,68. The answer moves to the
spare phase zero, with no missed frame.

Advance the guard START by one tick so there is
one complete released tick before the first open
test. Close three preceding tests. For W=2 prime
the gate with two closed positions. At maximum
width the new START lands on tick zero. Keep the
late START as an explicit negative control, and
retain the separate W=2 failure with the corrected
startup. Retry all short cases within a fresh
one-million-edge limit and the earlier host bounds.
Require the late START to reproduce **the original
traces** before accepting the correction. The byte
budget has not yet been used.

### Clearing one more tick

`switch-test-02` passed all six tests and
`switch-source-02` passed 23 sessions (402,686
chip edges) at `6ddb6bed`. `switch-compare-01`
reassembled the original failure in source order,
matching the full trace digest for the late-START
control `488f2176e0bc3c058beb981a63fe1eef11d0ad0e37cb289458ecac26b340c408`
over 9,186 chip edges. The four combinations of zero
or one tick feedback delay and zero or one tick
veto delay all stop at 422 after the change. With
the faster two-tick test spacing the fresh failure
is 384 instead of 388. Even the phase is plausible
there (3 instead of 1).

One additional vote in the third of four teams changes
the sum modulo seven from the phase 4 to 3. The private
phase starts at 6. The preselected increments are
3,2,6,4 with 3 and 2 already enabled. One extra vote
modifies seven positions at one port. The BUSY
transitions are 1,650 and 1,614 after installation.
The bills are 3 and 2. At each call the two branches
have the same bill on a **fixed incoming phase**.
Subsequent calls can now see different phases and
incur different bills. A uniform charge per call
would remove this dependence. This run uses 21 devices,
36 sweeps, and 2,712 wall clocks. Reading the
timestamp is external.

### A byte held in one guard

`switch-source-03` passed the two long source cases
in 189 seconds at `6ddb6bed`. Starting in phase 256,
no vote leaves the phase at 256. A vote wraps it
to 1. The last guard BUSY fall moves from 134,247 to
133,737 observer ticks after installation, exactly
255 phase spacings. Both pay one missed frame.
All packet responses agree, including across the
65,535-bit seams. This realizes the predicted **byte
state**, with one spare phase and a two-word guard
image. Its program is largely external.

| Per trial | Cost |
| --- | ---: |
| Half-rate guard devices | 1 |
| Full-rate TX devices | 9 |
| Edited TX data bits | 256 |
| Total TX bits | 264,712 |
| Commands with cold installation | 4,191 |
| Transaction clocks summed in local units | 1,039,218 |
| Fast ticks from reset through release | 271,490 |
| Local chip edges | 2,572,531 |

The hardware register costs one guard, the full
operation ten devices and two lines. A CPU with
the value in hand can increment a byte trivially.
The useful operation here is a **vote on a
phase unknown to the voters**, with no feedback
of that phase into the schedules.

### Replay decision

Select `switch_small switch_controls switch_teams
switch_byte` in order for the digital run. Predict
25 sessions, 5,547,748 chip edges per model,
trace `727a2e8d843bdef282ce41c91fdc7970a33caa20e1764d68847cc258ba919c28`.
Allow 5.7 million edges per model and regenerated
source comparison. Match all reports to the two
passing pilots outside model flag and partitioning
and match RTL to guard-03 functional gates as in
[arbitration](collective-arbitration.md#replay-decision).
Keep both timing failures including their wrong
answers. The aligned clocks use a fixed 2:1 ratio
or equal rate. No skew outside the chosen cases
or physical loading is covered.

### Replay

`switch-01` at `890dc896` completed in 2,286
seconds. The trace digest, all 25 cold starts
and all 5,547,748 device edges matched the
prediction. Compared all suite files byte for
byte across RTL and guard-03 zero-delay gates,
then against both passing source pilots using
the exclusions above. Both displaced timings
retained their wrong results. Result digest
`3a084c61fe7c8e22e01ba7cc5a84c0547069243bf3ca8186dee25a8b3669f90f`.
Preserve `build/collective/switch-01/passed.json`,
the suite JSON and both passing pilots locally.
No analog or physical qualification follows.
