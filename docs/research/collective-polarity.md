# A shared result that leaves the differences intact

At `37b1879d`, try the [three-slot test](collective-questions.md)
as a different representation of n independent bits.
Keep the [consolidation budgets](collective-language.md#comparison-contract).
Use one proof thread while the current replay runs.
No new chip or physical claims. Test later within
the same finite replay budget. Keep failed comparisons.

## One instruction

Data bits xᵢ are permissions to speak. One additional
temporary site starts ready. For any selected set S,
try the transformation

    R(S) x = x    if some selected bit is one
             ¬x   otherwise.

1. Ask S on B. Every ready site listens. Renew
   both holds. Now **all old zeros are at 5**.
   The temporary site is ready just on silence.
2. On B ask only the temporary site and remove
   the early marker. Every old zero should cross
   to B iff the second answer is positive.
3. Let anybody ready offer on A. Listen only at
   data sites. Expire both. When nobody is ready
   the intended result must already be all ones.

Check both charges, the public words and the exact
boundary for repetition. Count the last vote even
if it can be made constant using another participant.
Test absolute complement, reference to a single
voter, a general group and empty or full input.
What does an ordered program have to pay?

## A computation in one extra bit

Two words related by global complement agree on
every pairwise comparison. Each instruction preserves
that equivalence class and acts on just its polarity.
Use a reference bit a alongside m data bits.
Let Z be the set agreeing with the reference. It
remains the same after any number of instructions.

For S containing the reference and K, the instruction
appears to set a to one exactly when K is contained
in Z, keeping a in every other case. The empty
selection instead inverts a. These two instructions
could implement **any** Boolean function of Z. Try
overriding the result in increasing order of the
size of K. Recover each original bit locally from
the returned bit and the final permission, or
normalize everyone back after sampling.

Try charging the smallest number of subset tests
rather than the raw table size. Is parity forced
to visit every nonempty subset in this fragment?
Keep that language separate from the larger set
of selectors **without** the reference, the
adaptive product questions, the direct bank and
the ordered fragment. Look for uses where the
reference computation itself changes the next
decision. Check the actual time, uploads, host
ports and alternatives before claiming an advantage.

## An observation inside the computation

Try inserting an A probe at any boundary and
resuming from the same state. Allow a timed suffix.
The host receives the marked bit at ordinary final
readout. There is no new input from the host. Run
the subset compiler, mark the result on the
reference, then normalize the reference back to
one in three slots. Require the final data to be
exactly the original bits in the ordinary direct
code. Prove the corresponding mask and policy
for any suffix, not just normalization.

## What the three slots do

[Polarity.move](../../Pinwheel/Collective/FlowPolarity.lean)
works for every register width and selected set.
Let q be the OR of the selected bits. The three
public answers in occupied times are

    B if q,    B if not q,    A if not q or any old zero.

An empty last slot occurs when q is true and **all**
old bits were one. In this case every site was on
B and the last release is sufficient. At each
data site i the result is xᵢ == q. A single
source therefore reinterprets a whole register
as agreement with that bit. Selecting nobody
complements **all** inputs with an identical
public word. Compare [the ordered lower bound](collective-language.md#the-order-invariant)
of at least n public answer bits in that case.
The private state matters. This is not a privacy
guarantee.

The extra site pays 2·(1−q) relay and 2q detector
charges. Each data site pays one relay charge
for a positive contribution in slot one and one
if its result is zero. Its detector pays one
plus the indicator of (old zero or q). The
temporary site ends ready. Exactly 36 slow
protocol ticks pass before another instruction
can start, assuming timely service.

## The reference bit as an accumulator

Represent z on m bits by putting a at the
reference and (zᵢ == a) at every other position.
Thus all comparisons with the reference remain
unchanged under global inversion.
[run_one](../../Pinwheel/Collective/FlowReference.lean)
gives two operations on a.

| Selected voters | Action |
| --- | --- |
| Nobody | Flip a |
| Reference and K | Set a if all zᵢ in K are one |

These operations suffice for every Boolean
function of z. Use [the previous order of
sets](../../Pinwheel/Collective/ColorsRows.lean)
so a strict subset always comes first. Write
f(K) whenever K is contained in the support of
z. The last matching row is exactly z.
[code](../../Pinwheel/Collective/FlowOverrides.lean)
stores a change of polarity between successive
writes of opposite values. It costs at most one
flip per row plus a final normalization of the
encoding, even for writes of zero. No state
representation depends on the measured answer.

**Parity is expensive here.** If a nonempty
test K is missing, consider input K and the last
anchored rule that fires on it. If there is one,
it tests a proper subset. Remove one bit outside
that subset. The same rule fires and no later one
can begin to fire. If no rule fired, remove any
bit. No later unconditional flip separates the
results. Hence [required](../../Pinwheel/Collective/FlowParityRows.lean)
forces at least 2ᵐ−1 anchored tests even with
free flips. This is a restriction on this
instruction set. It does not cover arbitrary
selections omitting the reference. A shared
meter with a parity table just needs one poll
per bit.

## Restoring the register

[Moves.mark](../../Pinwheel/Collective/FlowMark.lean)
allows any prefix moving to a known state and any
suffix that accepts it. Insert a vote without
listeners. Measure only this vote. The other
slots use the empty selection mask and always
count one. At the end the only two possible
addresses differ by the bit at the marked
boundary. The logical suffix proceeds as before.
The physical schedule needs the extra slot, its
credits, TX cells and new RX policy.

[Polarity.device](../../Pinwheel/Collective/FlowRestore.lean)
loads once with the reference high. Run any list
of r selections, mark the reference and select the
reference alone. This last instruction makes it
one. At that boundary all logical bits and the
temporary site have their loaded values. The
meter still has the answer from three slots ago.
The final blank then clears the register.
`lookup` specializes this to a truth table.

* Sites m+2. Slots 3r+5. For the generic table
  r ≤ 2·2ᵐ+1. A short list can be much better.
* The proof is conditional on the [physical
  premises](collective-reciprocity.md#what-the-theorem-checks)
  at the marked time and through readout. Restoring
  the logical register does not restore credits,
  time, completed votes or host service.
* Builds `flow-proof-50..55`. Joint axiom checks
  for complement, the parity bound, restoration
  and lookup show at most the standard three.
  Packet correspondence and digital tests are
  separate obligations.

The [emitter](../../scripts/collective/flow_polarity.py)
uses None for an unconditional flip and an integer mask
for a selection that includes the reference.
[Independent tests](../../test/test_collective_flow_polarity.py)
cover all 256 functions on three bits, every source
selection at five data bits and both the marked and
restored state on a priority list.
