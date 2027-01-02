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

## Pin experiment after the host check

`arbitration-test-02` passed all six groups,
including every triple of two 2-bit words and all
512 single-contest assignments of three 2-bit scores
and three flags. For a first source test, try the
actual connected cold load (`joined=True`). All
images can have exactly two words. Include a known
bad reader phase on the same input, tied flags with a
losing vote, and a longer repeat. Inspect all the
inputs and enables of the relays, detectors, clocks,
parity gate, table and receiver against the raw
prediction. Check every export, charge and stop.
Allow up to 400,000 combined source edges for these
small programs and diagnosis.

Assuming the small test works, execute the two 512-party
inputs above. Change one **unique** second-word
winner's low bit. The two private copies should be
in the same TX packet. Require unchanged control
fields and reply packets except for the single RX
datum and checksum. At 4,055×1,541 each the pair
should have 12,497,510 edges. Allow 12.6 million source
edges. Keep individual reports, inspect the budget
again before registration for replay and separate the
trace claims from the general proof.

Also try [using distinct data in the two copies](collective-admissions.md).
This changes the question from who has the best
priority to how the communication can program the
next interaction.

### Nine small source results

`arbitration-source-01` at `55ac48de` with the pending
[public programs](../../scripts/collective/arbitration_pins.py)
added reached 345,878 chip edges. Cold load worked
with the nets connected throughout. No input was
preloaded on a guard. Each participant saw exactly
the two predicted completion dates. The table, clock,
idle and last-tick enables and guard inputs were
checked through the public close.

* For the four-party two-word example the parity
  receiver sampled at 1,527 or 1,523 after upload,
  outputting 1 or 0. Both ran for 4,055 clocks
  from cold through release on 17 ports. Exactly
  two bits of one data packet changed with one
  private bit. The command checks ignore the
  consequent CRC changes.
* With one extra listener (`Cell` LOW 4 HIGH 7,
  RX only) the five successive 8-bit contests
  returned 45 samples through ordinary host RX,
  including one blank after each word. Adding a
  flag slot per contest returned 50. The markers
  included split opinions among the three winners
  of the second auction and the two winners of
  the fifth auction. These two runs used 15 devices,
  respectively 94 and 97 transactions, 2,523 and
  2,663 wall clocks.
* Shifting the parity reader by **one tick** on
  the 2-bit pair did not change the listener's
  transcript 110100. The reader instead heard
  the mandatory tick at five, counted two ones,
  sampled at 420 instead of 423 and returned
  **0 instead of 1**, with no command failure.

These sessions include independent two-bit and
one-bit contests. The large trial uses just the
parity receiver, with no extra listener.

## 512 parties through the source model

`arbitration-source-02` passed both cases. Independent
ports begin their cold installations together. The
same single shared information-bearing wire B and
data-independent clock S serve the whole contest.
Each of 512 private Y wires connects only the three
devices at one participant. Another three local
connections serve the reader.

| Both runs | Value |
| --- | ---: |
| Parallel devices and host ports | 1,541 |
| Instructions per device, including HALT | 2 |
| Original private score bits | 49,152 |
| TX bits across all ports | 202,123 |
| Original private bits changed | 1 |
| Bits changed in the repeated TX data | 2 in a single packet |
| Relay hits in the two contests | 1,164 |
| Inhibition hits in the two contests | 49,010 |
| Commands including installation | 11,299 |
| Aggregate transaction clocks, excluding reset and gaps | 2,779,037 |
| Longest wall time, reset to release | 4,055 |
| Chip edges | 6,248,755 |

The first maximum is 2⁴⁷+3 at party zero. Party
one wins the other contest with 2⁴⁷ or 2⁴⁷+1.
Only decision 96 changes in the 98-slot record.
All private completion times agree. The reader's
counter finishes four clocks earlier in the second run.
RX samples at 1,527 and 1,523 respectively, returning
1 then 0. Of 6,676 runtime responses, one changes
in its single RX data bit and checksum alone.

The proved [one-batch bound](collective-rounds.md#4429-positions-for-one-bit)
is 4,429 positions. Even the full elapsed time of
this design at one observation of B per tick is below
that. The host integer calculation using the full
binomial bound instead of rectangular bands gives
4,592. The comparison is a worst-case requirement on
a fixed encoding of **all** inputs of this size.
No lower bound follows for these two instances alone.
Decisions feed back to the next slot. The same savings
can be available to other adaptive devices.

### Replay decision

Select `arbitration_small arbitration_controls
arbitration_flags arbitration_pilot arbitration_panel`
in this order. Allow 13 million chip edges per digital
model and for each of the two regenerated source
comparisons. Expect 11 sessions, 12,843,388 edges and
trace `c819af2ce04b8aa3cf18ec9186a57f0dc3aeef754af4fafb232f1742cc253c79`.
Check every source field against the pilots except
for the source-only flag and simulator partitioning.
Require both guard-03 functional cell and RTL reports
to agree. Keep the shifted-reader error. Same tool,
memory and concurrency limits as the
[single-wire experiment](collective-one-wire.md#replay-decision).
There is no physical fan-in, clock-rate or load claim.

### Stronger numerical certificate

The same bound of 4,592 observations is now
[proved in Lean](collective-rounds.md#4592-is-certified).
The 4,055-clock target has a margin of **537**.
This compares one data observation per tick.
Running a decoded fixed transmitter faster than
one position per tick would change the units.

### Both digital replays agree

`arbitration-01` at clean `3c8fbffe` reproduced the
predicted 12,843,388 edges in 11 sessions **per
model**, with the predicted trace identity. The
RTL and guard-03 functional gate reports were
byte-identical with result digest
`ce812f16df41d5b790478b5324ebbae270fc713745ca3511a6d5264754ba8041`.
All fields matched `arbitration-source-01` and
`arbitration-source-02` apart from the two expected
source and partition fields, including the deliberate
silent reader error. The two 512-party transcripts
therefore give the same 4,055-clock result at both
digital cuts. The run took 5,378.619 seconds.

The physical experiment remains open. Source
resolution runs the whole network together.
Digital replay checks partitions against those
predicted raw inputs and reconstructs connections
from all the resulting drives. This covers a
zero-delay digital network and fixed service.
Neither the elapsed simulation time nor a trace
with assumed simultaneous clocks measures fan-out,
propagation, host feasibility on one CPU or board
speed.

## What the private clocks measure

The contest now has [an invariant](../../Pinwheel/Collective/RadixOffer.lean).
A live group stays nonempty. The public bits encode
[its attained maximum](../../Pinwheel/Collective/RadixNumber.lean).
All ties survive. The next offer tests a predicate
on *just* this set (`Radix.supported`).

At each step the relay pays one iff the party
was eligible before, and the detector pays one
iff the party is ineligible after. Thus for **any**
initial mode the two charges together equal the
number of bits plus the change of ineligibility.
Starting live, a loss contributes exactly one
extra charge. Moreover, when a score first differs
from the public maximum, their numeric XOR has
[a one exactly there as its leading bit](../../Pinwheel/Collective/RadixXor.lean).
The detector then pays for that entire suffix.
[Balance and xor_time](../../Pinwheel/Collective/RadixBalance.lean)
prove both equations, including on an empty word.
These are per-word consequences of the guard
transition. They concern the credits before the
closing drain. Local builds `radix-proof-01..04`.

### From the first bit to both fetches

[Composition](../../Pinwheel/Collective/RadixSeason.lean)
allows any nonempty series of columns of possibly
different widths. A blank after each column makes
the public words concatenate and the charges add.
Let T be the first tick after the final blank and
E=T+4N+14. For one participant, let b be the sum
of XOR bit lengths and L its number of losses.
With N total data bits and N+1 credits per role,
[Radix.physical](../../Pinwheel/Collective/RadixClocks.lean)
derives the entire public answer and the two fetches

    T + 4(b−L) + 4      E + 12(N−b) + 4.

Also L ≤ b ≤ N. Thus, after subtracting the two
origins and scaling, the numbers read are the
number of bits strictly *after* losing, and the
number of matching leading bits, summed over the
columns. Their sum subtracted from N gives L.
No need for a per-contest output log to recover
both statistics. This measures a private BUSY
transition with a known origin. A host sampling
BUSY only at arbitrary packet boundaries cannot
assume these exact dates.

Local builds `radix-proof-05..06`. The theorem uses
the installed guards, continuing clocks, private
TX and strobe contacts, connections and closing
levels of `Inhibit.program`. It does not prove the
host or the reader. The pin runs check those layers
for the selected tapes.

## Two exact interfaces

[Radix.classify](../../Pinwheel/Collective/RadixCompare.lean)
identifies two contests whenever they have the same
survivors on *every* participating list and starting
state with at least one live entry. Equivalently
they order every pair identically, including ties.
All two-party tests with fresh entrants suffice.
Concatenating contests with no intervening blank
refines ties in lexicographic order. The identities
xx=x and xyx=xy hold for this observation, even in
longer words (`Radix.substitute`).

Keep instead the width of the program and the
two private charges at every participant. For any
one initially live pair the loser tells us
how many slots remain, inclusive, at its first
difference. Write this number as d(i,j), zero on
ties. Then [Radix.classify_timed](../../Pinwheel/Collective/RadixTimed.lean)
says two programs are interchangeable **exactly**
when their lengths, orders and all d agree.
These charges already determine the survivors by
balance. Conversely take any surviving j.
For each initially live i its charge b is d(i,j).
Initially muted participants pay one detector hit
per bit. Balance recovers the relay charges.

The [composition law](../../Pinwheel/Collective/RadixDepth.lean)
on each pair is

    d(xy) = d(x) + length(y)  if x separates the pair
            d(y)              otherwise.

It preserves equivalence in every larger word.
Compare 00 against 01 and then 00 against 10.
The second entrant wins both. Width is two in
each case. The first entrant pays one detector hit
in the former, two in the latter. Even an ignored
suffix has a cost here. The quoted equivalences
ignore the actual public bit values, which could
also be observed. Builds `radix-proof-07..09`.

The next [experiment](collective-prefixes.md) tries
to preserve both clocks while using spare positions
inside the contest to transmit fresh group decisions.
