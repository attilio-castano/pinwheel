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
