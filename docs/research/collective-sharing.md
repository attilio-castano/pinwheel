# When can two programs use the same wire at the same time?

At `282751c5` the [two-site reader](collective-readback.md#a-two-site-reader-reaches-both-minima)
uses three slots. Two such readers can destroy one
another's information in the same three slots.
Yet an [exclusive choice](collective-priority.md)
can run many programs on exactly the same dates.
Find a composition test between those extremes.

## Contract to test

Give each program separate sites, local offers,
listeners and the same number of slots. Within
each program allow arbitrary correlation between
inputs, offers, listeners and initial states.
Inputs of **different** programs vary independently
over specified nonempty families. First fix every
local program's renewal schedule across inputs.
The compiler may choose **new common markers**,
also fixed before execution. Any active speaker
can supply a vote at its time, as usual.

Require both programs to run just as if they were
alone, at every step. Preserve the four local
timing classes on every site. This should preserve
both individual bills as well. Expect the union
of public answers, so any unprotected observation
may change. Protect individual A or B bits if a
caller needs them. The meter and eventual transport
of those observations are separate questions.
Read the consequences for deadline, installation
and timing tolerance only after lowering the result.

This is a strong contract. If a program only
needs the final result, a temporary corruption
might repair itself. When two inputs are correlated,
e.g. one makes the other completely inactive,
we may need a different proof. Keep examples of
both failures of necessity.

## Interval hypothesis

At each of A and B the wire has three levels,
ordered by the earliest possible contact.

1. Nothing.
2. Renewal marker only.
3. Real vote. Any marker underneath is irrelevant.

Fix the incoming phase and local listener. Is
the inverse image of each intended outgoing
class a **product of intervals** of these levels?
Try changing one side at a time. Could two
unacceptable changes repair each other?
Find the answer for the four continuation
classes, then check what changes for exact
detector times or just the ready bit.

If this holds, make a small interface that can
be checked without knowing any other component
when summarizing one. For each time collect

* whether an offer can become a real vote,
* whether it must, and
* the common interval on all cases of local
  silence, including any local read requirement.

One component's possible vote should have to
fall in the interval of each other. Where joint
silence is possible, its fixed marker should be
allowed by every interval. Try deciding whether
a choice of common markers always follows from
**pairwise** compatibility. Count the necessary
summaries and distinguish all of them by concrete
environments. Test separately when the observer
only asks if a placement exists, and when the
observer wants every valid marker setting. Look
for a partial commutative operation and decide
whether idempotence survives.

## Comparison

Follow the [small comparison limits](collective-language.md#comparison-contract).
One proof thread during the connected run.
Use the existing update, composition, program
and packet interfaces. Aim for a model theorem
covering arbitrary widths and durations. Test
a scheduling algorithm against small exhaustive
joint searches including all marker choices,
then compare the actual Flow programs, bills
and raw pin tapes on useful examples. Count
work to produce the local summaries. Compare
with separate ports and serial execution where
those are legal. Keep any rejected placements
with their smallest witnesses. Do not infer
an electrical fan-out or clock guarantee from
these checks. No additional connected replay
planned here.
