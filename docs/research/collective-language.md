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
