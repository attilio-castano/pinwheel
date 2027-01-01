# Two parties commit on the same wire

[Priority and fields](collective-prefixes.md) use one
answer at a time. There is a second observation at
the tail of each pulse. Can we replace the single
vote by two independent offers and make their
acceptance reciprocal? Try a simultaneous operation
that cannot be implemented by doing the same two
deletions in either order.

## A slot with two decisions

Use the same relay, guard and detector as in
[arbitration](collective-arbitration.md), with
new contacts. Let each currently eligible participant
offer either A, B or nothing. The decisions a and b
say whether each offer occurred. Give every participant
two independent bits D and E. At the end of the
slot, inhibit those for which (a and D) or (b and E).
Renew earlier losses throughout. No always-eligible
participant needed if both sets are empty. Keep an
empty set empty until specifically told otherwise.

| Slow tick in slot | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8–11 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| S high | 1 | 0 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| Private TX releases Y | A | 1 | B | 1 | ¬D | 1 | ¬E | 1 | 1 |
| Common marker sinks bus | 0 | 0 | 0 | 0 | 0 | 1 | 0 | 1 | 0 |
| Resolved bus low | 0 | 0 | 0 | 0 | a | 1 | b | 1 | 0 |

Give all TX devices **two clocks per guard tick**.
A four-clock TX cell sampled on its second clock
and the boundary should supply exactly one choice
in a pair of slow ticks. For S use a fixed sink on
the boundary and on the first LOW cycle, then a
programmable two-cycle HIGH. For Y leave the
boundary released. Offset the marker source by one
slow clock, with a programmable pull at 5,7. Six
fast TX bits per slow slot per source. Check startup,
S and bus closure, all drains and the special last
boundary explicitly. Another option is a second TX
per contact to keep all devices at one rate.

### Prediction about the memory

The relay fires at 0 or 2, or stays quiet. An
eligible detector can first fire at 4 or 6.
It uses the same nine LOW clocks and one HIGH
as before. The next test is twelve ticks later.
If it held at 4, it can renew at 4 or 5. At 5
the marker maintains that state. The same argument
should give a second pair at 6 and 7. Delay the
first pair until 5 and the second until 7 in
a silent slot. Try choosing **which group to
release** by clearing just one marker, with both
offers disabled. Without the silence an early
loss returning at 5 might see a new pulse at 6.

A separated pair of decisions requires actual gaps
in the drives. Test the tempting change back to
consecutive eligibility ticks. Also try interrupting
one renewal and compare a one-tick displacement
of a whole group of private TX sources. An accepted
packet need not detect these errors.

## Why this operation?

1. **Handshake.** A is a willing first endpoint
   and B is a willing second. Use D=B and E=A.
   Both are removed if both are eligible and
   willing. With just one volunteer, leave it
   available. The first decision must use the
   same starting set as the second. Repeat with a
   different pair per slot for an ordered matching
   on any graph. No participant can take two
   jobs. Each accepted edge should leave its own
   date at *both* endpoints. Read this directly
   from their detector balances.
2. **One bit of group state.** Use the same rule
   on disjoint sets of volunteers. Both sets go
   quiet when both have a member. The union stays
   represented exactly when just one is present.
   This should implement XOR on group presence
   without collecting the values. Combine recursively
   and compare with the existing [streamed XOR](collective-logic.md).
3. **A policy on the matching.** A counter with
   eligibility at 4 and 6 tests the bus **high**.
   A stride of four cannot accept both ticks. It
   counts one iff at least one side was absent.
   Drain at fixed rate. This makes the number of
   successful handshakes an address for arbitrary
   policy data. Predict the RX sampling time and
   check a complete answer. Compare with exporting
   just the two pulse bits to the host.
4. **Algebra and efficiency.** Seek composition
   by disjoint subsets with specified live states.
   Bound the number of slots needed for cancellation,
   including any temporary storage. Try to disprove
   that one ordinary one-answer slot suffices for
   the same state transition. Price a solution
   with two separate buses too. Count costs at the
   two different rates before claiming a saving.

## Limits

Begin with Lean over the slot table and its wiring.
After the previously scheduled digital comparisons
use [the local limits](collective-protocols.md#initial-allocation).
One host problem at a time. For abstract searches
allow 1.8 million live states per partition and 50
million transitions, 20 minutes CPU per attempt.
Allow 50 million raw time and device updates for
the first guard checks. Decide the source pilots
after checking those predictions. No change to
the candidate and no assertion that board wiring
will meet these timing assumptions.

## How to read the total without reserving a second bus

The relay drain made an unexpectedly good clock.
Use the following alignment. T is the end of a
single 12-tick blank after n instructions. S goes
high and stays high at T. B has **no marker** until
the detector drain. Keep Y released until
E = T + 4n + 14, then pull every Y and B low.

The first relay can hit again at T. Its response
can pull B at T+4 and T+5, then T+8 and T+9,
and so on. Its last pulse may be shorter. The
two positions T+2+4k and T+3+4k must **all** be
clear, irrespective of when each relay finishes.
Assume no restart and released relay idles.

At another device use the same high-high guard
with stride four. Input X is a second shared
TX strobe, high only at 4 and 6 of active slots.
Now B is its data. At most one of those two tests
can succeed. It charges once if at least one offer
was missing. In the blank X stays low. Raise X at
T+2. If m pairs succeeded, this meter still has
m+1 credits. At T+2+4m it can always take the
last hit. Expect a stop at T+6+4m and its pin
change visible at T+7+4m. No delay for the
longest relay drain. Feed that pin to an RX with
an independent table on its other input.

An optional mask selects just 4 or just 6 on
each X strobe. The contribution to m then becomes
just that side's presence. Select neither for a
constant one. Multiple observers can choose their
own combinations. The counter and table are
extra devices and X costs an additional stream.
This is a bounded family of measurements.
The phase argument says where to take them.

[Slot tables](../../Pinwheel/Collective/DuplexPulse.lean),
[contacts](../../Pinwheel/Collective/DuplexWire.lean)
and [the packet proof](../../Pinwheel/Collective/DuplexClear.lean)
now give both votes, both private completion dates
and that schedule of gaps under the Digital Ready
assumptions. The pins can change at every tick.
Each trial still needs to check the two-clock TX
realization and service schedule.

### What the theorem checks

[Duplex.physical](../../Pinwheel/Collective/DuplexPolicy.lean)
now derives both private dates, the public answers
and an RX of an *arbitrary* policy of the masked total.
The derivation uses the Ready transition relation,
including the sampling delay, guard countdown, last
cell, HALT, the RX event and the readback contract
of [Address.report](../../Pinwheel/Collective/AddressExport.lean).
It assumes the guard starts, contact histories,
no early restart, the table drive, the receiver
request and continuing service conditions in those
definitions. In particular it does not derive these
histories from packet uploads.

Place table entry m at **T+6+4m** through T+8+4m.
The last two links (table to RX and counter to RX)
may independently show the current or previous tick
on each sample. The first raw trigger lies in the
last two ticks of that three-tick interval. No such
allowance applies to the feedback wires or to X.
A shift of X can change the selected predicate.

## A separation test

Fix the group, including any extra initially
ineligible members. Start each of three runs with
just A available, just B, or both. Can a *word*
from [the earlier one-vote language](collective-revival.md)
(including blanks) take those to A alone, B alone
and neither, respectively? Compare at a slot
boundary with the same fixed word in all three
runs. Test output eligibility, with the same
positive credit reserve. Ignore private dates
and transcript. In this model an unforced return
from an empty group revives everybody.

Look at the first change of *any* of the three
sets. A blank merges them. If a vote removes
one from the pair, the other endpoint should
be indistinguishable from its singleton. If
both are removed, one of the removed parties
must have been the speaker, hence should also
remove itself when alone. Try to prove that two
of the three images always coincide after such
a change. This leaves open a live auxiliary
member, a second network, changing the encoding
of a state, branching on receipts or a new way
of using the primitives.

### Three distinct outputs force the identity

[Obstruction.frozen](../../Pinwheel/Collective/ObstructionPair.lean)
establishes the stronger claim. For any two members
x,y of any fixed group, if the final live sets from
{x}, {y}, {x,y} are pairwise distinct, each of the
three inputs is unchanged. The proof factors out
the temporal phases using
[Revival.through](../../Pinwheel/Collective/RevivalLive.lean).
After the first collision that theorem rules out
using an earlier or later renewal to split a state
again. It does **not** imply that the private
completion dates agree.

Try an extra initially live member. In the old
language search the exact map on all four starts
∅, A, B, AB with h further live helpers. Project
the result back to A and B. Also ask to reclaim
all helpers live, or leave them all muted.
Run breadth first for h up to two, splitting
larger enumerations when necessary under the
abstract budget above. Verify constructive words
and seek a small invariant or finite certificate
for the lower bounds. Do a separate comparison
if the initial empty case is omitted.
