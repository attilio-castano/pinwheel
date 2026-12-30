# Ranked replies on a shared query

## Question and test

Can the result of a collective comparison determine who speaks
next, including on ties, without any host knowing the scores?
For a query bitmap Q, candidate i holds a bitmap Kᵢ and a payload
Vᵢ. Its score is the number of common ones. The desired reply is
the union of the payloads at the maximum score, then the union at
the next distinct score, and so on. One-hot payloads should recover
the ordered partition of the candidates. A client can ask for fewer
groups. An all-zero payload can be ordinary data, so include a valid
bit if the client needs to distinguish an empty group.

The [variable threshold](collective-protocols.md) already counts
common events. The new hypothesis is that **the end of the count
can change the other counts**. After the input phase continue giving
all counters one hit per period. On finishing, hold the common
query wire low while transmitting a payload on two other wires.
When the query is released the remaining counters can resume from
their current deficits. Equal deficits should finish together.
If the line falls too late the next group can finish early.

Using `cc00cbf7` on the local research branch, first derive the
schedules, cost and failure conditions on paper and check them
against an independent tick model. Prove what the comparison
computes, its transmission costs under explicit input assumptions
and how the pause composes with a second round. Compare with sending
every key to one processor and with broadcasting Q to processors
that can count locally. Charge every data stream, installed image,
START, result and clock. A saving at the reader need not save total
traffic. Characterize the role of the timing assumption separately.

Use the [same runner and guard-03 inputs](collective-protocols.md#replay)
for selected pin checks, after the large five-state replay. For more
than four chips simulate partitions in succession. Verify at every
edge that **all** assumed inputs agree with resolving the recorded
pre-edge outputs of the whole circuit, including the feedback.
Check every public reply and completion. Cover ties, the smallest
and largest scores, adjacent scores, reused programs, a long input,
early and late takeover and a control with the pause removed.
Keep a failing transaction and distinguish it from a wrong answer
with successful host receipts. Start with short cases and budget
up to two million more chip edges for RTL and a smaller gate sample,
subject to the [shared resource limits](collective-protocols.md#initial-allocation).
Stop on unexplained disagreement or resource pressure. No modification
of the core or competition candidate, external systems or publication.
