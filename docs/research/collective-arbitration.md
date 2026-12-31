# Repeated arbitration by renewing a losing pulse

Can three Pinwheel devices per participant arbitrate a
whole series of contests with **no intervening host
decisions**? Start with most-significant-bit-first
priority, a familiar idea from
[CAN arbitration](https://www.ti.com/lit/an/sloa101b/sloa101b.pdf#page=4).
Here dominant one wins. The question is whether two
ordinary waits can remember an arbitrary early loss,
extend that memory just long enough, and erase it
without a reset command. Try to compute on the resulting
bit stream directly. Compare the [one-shot costs](collective-rounds.md)
of learning even a single bit about many maxima.

## Prediction before testing

Number each slot locally from t=0. One data bit per
**12** raw ticks, one blank slot between words. Three
devices per party. An independent clock supplies S
to all relays. All relay outputs share bus B. Within
each party the TX and a loss detector share Y. All
drivers either release or pull low. First try exact
times with two-stage sampling. Analyze skew separately.

* S is high only at ticks 0,1 of each data slot. Try a
  12-clock TX cell with LOW 2 and HIGH 9. The TX output
  sinks on boundaries and on a blank, the second output
  sinks through HIGH. Join the two.
* Y offers the current bit b twice and then a constant
  one, in three four-clock cells. One means release.
  Align the first TX cell to −2. Release on boundaries.
  In particular Y=b at 0 and 4, Y=1 at 1,5,6 unless a
  loss detector is active.
* Each relay tests S and Y both high. A match at raw
  u sinks B at u+4,u+5, then releases. Use LOW one
  and HIGH one, guard on both high, idle to be tested.
  With a live prefix, a one fires at 0 and a zero at 1.
* Each loss detector tests Y and B both low. Try LOW
  nine, HIGH one. A hit at u sinks Y at u+4 through
  u+13 inclusive. Next eligible at u+12. Choose enough
  credits to avoid the special last boundary during data.

The bus should be low at 4 iff any live one, at 6 iff
any live zero, and **always** at 5. That common tick
could be used to retain the losing state.

A live zero facing a one loses at tick 4 and suppresses
itself at the next eligibility times 0,1. The losing
pulse *also* covers the next comparison at 4,5. With
a subsequent winner bit zero it should renew itself
at 5 even though B is high at 4. From phase 5 it
should stay in phase 5. A blank slot with no eligibility
should allow it to lapse. This yields a three-state
description per party. The first global observation
carries the maximum bit, the last distinguishes an
unopposed winner from a split. Among the survivors
all bits agree after the vote.

## Closing, readout and comparisons

Use fixed START counts, one program per role, common
host schedules and no adaptive control messages.
Check for false initial hits. After a final blank
hold Y and S high so all relays can finish with fixed
budgets. Let B go low at idle. Then take every Y low
to clear any remaining detector credits. Count this
drain and look for a shorter one. Check every host
transaction and actual enable, including the special
last hit. Correctness under continuous clocks alone
does not imply successful command service.

Try returning the whole stream of maxima in normal
RX and separately returning only parity of the sum
of maxima. Try reading winners and common-prefix
lengths from the private clocks. Include ties, a lost
high word followed by all ones, changes in consecutive
directions and one-bit outside-margin counterexamples.
Measure when adaptivity saves time, including deployment,
synchronization, local TX expansion, private links and
clocks. Compare with unary OR, a binary blackboard
and direct collection of all inputs. Do not claim novelty
for the arbitration rule or equivalence to CAN.

Use the [current limits](collective-protocols.md#initial-allocation).
Start with proofs and an independent executable raw guard
model. Up to 20 minutes single thread, 1.9 million live
cases per partition, 100 million raw guard ticks. Register
source and gate plans after the host tests. Keep failed
cases under fresh tags. This is the existing digital
device. No layout work or electrical assumptions.
