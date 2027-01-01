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

## A target with a strict comparison

Use two unsigned 48-bit columns and 512 parties.
Ask only for parity of the sum of the two maxima,
equivalently the XOR of the winning low bits.
[Even with unlimited private computation](collective-rounds.md#4429-positions-for-one-bit)
one simultaneous **nonadaptive** binary OR plan
needs 4,429 observed positions in the worst case.
The following prediction is for one adaptive data
wire with common data-independent clocks. Verify
**every** wall tick including host and boot.
Count all local costs too. A practical fan-in of
512 on a physical line is not assumed.

Let N=96 payload bits and M=98 slots including both
blanks. Use first data t=340 after installation and
T=t+12M=1,516. Each relay and detector gets N+1
credits. Let a and b be their hit counts in data.
These counts are private and never sent to the host.

1. At T let the clock source release S and clamp B
   continuously low on a separate pad. The blank at
   the end has let Y rise even for every loser. Add
   N+4 constant ones to each Y TX after the 3M bits.
   Expect Y to remain high until E=T−2+4(N+4)=1,914.
   This drains the relays, whose predicted fetches
   are T+4(N−a)+4. Y sinks in idle. Thus each
   detector should enter a dense drain at E and
   finish at E+12(N−b)+4. Release at E+12N+8.
2. On a reader-local clock, make a one-tick high at
   tick four of the last *bit* of each word, with
   both other parties' logic and the blank ignored.
   Try a four-tick TX cell starting at t+2 with
   LOW two, HIGH one. Mask the LOW phase and
   boundary, encode the two selected pulses in TX,
   and release at T+2.
3. One listener, stride four and three credits,
   accepts B low at those high ticks. With c
   selected ones expect fetch X=T+2+4(3−c).
   Trigger on its idle marker at X+1. A local
   three-bit TX table at T+7 should return 0,1,0
   for c=2,1,0. Require one RX export and a fixed
   close. Begin this export after T+32 to allow
   both the acknowledgment and the final release
   to complete during the detector drain.
4. With three two-word devices per party, one S
   source and four local reader devices the count
   is 1,541. At 736 cold clocks and 245 clocks
   for RELEASE the target is 4,055 all-in wall
   clocks. This would be a strict advantage over
   a fixed simultaneous encoder at one binary
   observation per clock. Count host ports, local
   service work, pulses and total chip edges.
   A purpose-built adaptive priority circuit can
   also benefit from arbitration.

Try a pair in which all but one bit of one offer
remain fixed, a first word winner would lose the
second, the unordered winning low bits change
parity and even the conditional losses on every
party remain unchanged. A candidate has two tied
prefixes on the second word with the last bit one
on a unique surviving party. Change that low bit
alone in an uncontested position. The last-bit
competitor should have dropped out **earlier**.
This leaves the whole public decision determined
by prefix competition followed by one last pulse.
No workload promise is used in the bound.

This is a host prediction under the same limits.
Choose smaller wiring controls, estimate source
and gate work, and register the large replay only
after testing the raw model.

### Additional outputs at the same cost

Predict b equals the sum, over words, of the bit length
of the numeric XOR of this party's value with the maximum.
It is the number of positions **from** first difference
through the end, inclusive, zero on a tie. A losing
party fires both its relay and detector once on first
difference. It has exactly one or the other on every
other data bit. Thus a+b−N should count words lost,
and N−b the total number of matching leading bits.
These values could be read from the two private
fetches. Test against direct integer maxima and
XOR. No privacy claim is possible for those dates.

Try one optional suffix slot before each blank.
Every surviving tie can still speak. If all offer
one there, a local pulse at tick five of that
slot should now indicate a **win**, including
ties. Instead offer a fresh local Boolean flag
and the shared result at tick four should be
the OR of flags of **exactly the maximizers**.
Tick six should provide the dual test. This
allows comparing, for example, unanimous and
divided support at the winning score. Try taking
each party's private predicate only on wins and
listen to how many contests received support.
Charge the extra slot, readout and local tests.
These alternatives have a separate cost from
the two-word target.

## What the ties remember

At slot boundaries compare two observables.

* Survivor set. Successive masks refine ties
  lexicographically. Check the product of ordered
  partitions, a classical left regular band
  [described by Brown, §2.3](https://pi.math.cornell.edu/~kbrown/scan/2000.0013.pdf#page=9).
  Expect xyx=xy and x²=x. Try identifying this
  product exactly by its action on all pairs.
  How many binary phases are needed to realize
  a given class?
* Private clock. The order alone loses the first
  depth at which two values separate. Expect an
  ordered binary tree with marked split depths,
  acting by refinement within ties. A sequence
  of split depths at adjacent boundaries should
  be admissible exactly when the minimum on every
  interval occurs uniquely. Try proving that and
  an optimal compiler. Compare equal orders with
  unequal clocks. Count information that survives
  even when no payload is sent.

Investigate [self feedback](collective-self.md)
in its own right. The two overlapping ticks that
renew a losing phase may also let a single observer
reorder its own state.

### Offer limit check

`arbitration-test-01` had one failed assertion in
`test_size`. I had classified 500 words of 32 bits as
oversized. Their encoded cost is 131×500+4 = 65,504
which fits. Keep this as a positive case alongside
a single width of 16,382 (exactly 65,535 offers).
Expect both one more 32-bit contest and one more
bit in the single contest to exceed capacity.
Rerun the same small cases within the original allowance.
