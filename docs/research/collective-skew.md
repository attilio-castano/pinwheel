# One clock of uncertainty at every input

Question opened at `68206128`. A single extra tick between
a grant and its returning guard [changed a positive answer
to a negative one](collective-options.md#physical-and-host-costs).
Can we **program** a delay budget on the same engines?

## Comparison

Keep the two private tables, [offers](collective-options.md#offers),
feedback recurrence, two-option choice rule and credit
counts. Read out a plan using one timestamp and local
RX data. Count every chip, including padding for small
cases. Hold frequency and host transport fixed. Compare
the 512-window, eight-requirement plan with the original
schedule. Separately increase k to 12, holding N fixed.
Compare cold costs and parallel alternatives with the
[serial lower bound](collective-formulas.md), including
where we lose. Vary the delay pattern, with all zero,
all one, mixed assignments and an out-of-budget control.
Check contacts, terminal pulse, every enable, returned
bits, selected assignment and all acknowledgments.

The stronger goal is correctness for **every** choice
of observing a driver either now or one tick ago,
independently across paths and ticks. Include clock
masks, clamps, data, feedback and duplex readout. Assume
a common digital timebase for execution, host service
and timestamps. Delayed input is still boolean, with
a driven zero dominating. This excludes arbitrary
frequency error, extra uncertainty in the synchronizer
and any analog or pad claim. The existing executable
bank uses one fixed delay per directed tap. Seek proofs
covering the larger uncertainty set independently of
those test vectors.

## Construction to try

* A starts at T = t+2 for fast TX reservation t = 350.
  B starts six ticks later. Repeat every 12. Let each
  raw clock enable span two ticks. With a one-tick lag
  it can be seen somewhere in 0–2 and **must** be seen
  at 1. Keep the data unchanged throughout the union of
  these possibilities. A positive guard fires at offset
  0 or 1. A negative guard must still suppress tests at 2.
* A low length of 4 and a high length of 1 put the guard
  pulse at 4–8 relative to a hit. Including both launch
  jitter and path delay, the pulse should always cover
  the opposite aperture 6–8. Start one returning guard
  at T−3 to cover the first A opportunity. Start the
  other guards at T−12. There must be no accumulation
  of timing error over rows.
* Two mask drivers per strobe, using spare TX pins as
  before. Opening drivers sink during low and closing
  drivers sink during high. In each pair advance the
  opener relative to the closer so their boundary
  transitions cannot create a second strobe. The table
  gives reservation deltas relative to t, lengths and
  RX sample positions relative to t+12j. Assign the
  same delta within each offer lane.

| Slow role | Delta | Low | Raw RX |
| --- | ---: | ---: | ---: |
| A opens | −3 | 4 | −1 |
| A closes | −1 | 4 | 1 |
| B opens | −1 | 8 | 5 |
| B closes | 0 | 9 | 7 |

* Keep the blank E = T+12N. Start all clamps at E+5.
  Try low length 7, high length 2, giving simultaneous
  clear opportunities at E+13+10j. Even if a pulse
  from j−1 blocks the first tick, the second should
  be clear. Predict the BUSY fall of an echo in
  **E+17+10r through E+18+10r** for first index r
  (N on failure). Test that integer division recovers
  r. Charge the full clearance cost including release.

Use at most four million initial source chip edges,
one simulator or search at a time, at most four vvp
workers, at most two million live cases per search
partition, fresh tags below `build/collective/`.
Decide the RTL and functional gate replay panel after
the source observations. Use a single Lean thread for
proof development. No change to hardware or entry.

### Initial controls

The first eight small source executions recovered the
answers at zero and one, including a mixed case designed
to make the earliest B test coincide with the latest
possible blocking pulse. Increasing the grant delay to
two in that case produced the intended wrong answer.
Add a second large 8-column table at the *same* mixed
delays to test whether the identical-packet example
survives. The four large sessions should add 3,558,840
edges to the small cases' 194,334.

### Separate one path

The original beyond-budget control delayed both option
outputs to B by two. Only the first grant is present.
Tighten the control to change **only** that directed path
from one to two. Retain both results. Repeat the four
controls at a further 95,184 source edges, still within
the four million total.

## Source results and decision to replay

[Programs and wiring](../../scripts/collective/skew_pins.py),
[tests](../../test/test_collective_skew.py).
Each row is a fixed host schedule. Counts of delayed
paths and contacts refer to individual connections and
hits, including clearing. The two contact columns count
hits on the first and second admissible ticks.

| Session | Delayed paths | First | Second | BUSY | Answer |
| --- | ---: | ---: | ---: | ---: | --- |
| Same 8 | 0/218 | 13,851 | 0 | 10,719 | 347, 10101000 |
| Offset 8 | 116/218 | 4,521 | 9,330 | 10,720 | 347, 10101000 |
| Prior 8 | 116/218 | 4,983 | 8,868 | 7,440 | 19, 10010001 |
| Larger 12 | 165/336 | 7,870 | 12,650 | 10,720 | 347, 010100100001 |

All times include the 736-clock boot. In Offset and
Prior **all 702 runtime reply packets still match**.
Their fall times differ by 3,280. Across different delays
expect ±1 tick for any one fixed answer. Decode by
subtracting 7,249 and dividing by ten, requiring remainder
zero or one. The two receivers get the same assignment.
For k = 12 we kept the earlier conflicts, added four
compatible offers per window and permuted the requirements
independently in each row. This is an example on synthetic
data. The serial bound concerns worst-case unrestricted
inputs.

| Cost for N = 512 | Original 8 | Offset 8 | Larger 12 |
| --- | ---: | ---: | ---: |
| Chips | 63 | 63 | 93 |
| Passive networks | 26 | 26 | 38 |
| Offered bits including blank | 24,624 | 24,624 | 36,936 |
| Host commands including cold install | 891 | 891 | 1,329 |
| Aggregate host service clocks excluding reset | 220,023 | 220,023 | 328,197 |
| Last raw RX sample | 5,185 | 7,237 | 7,237 |
| Last RX data reply complete | 5,602 | 7,650 | 7,650 |
| Cold through release | 7,495 | 12,620 | 12,620 |
| Serial bits, both must learn first index, at least | 9,512 | 9,512 | 14,267 |

At eight requirements the extra tolerance costs more
than the old advantage over one serial bit per tick.
At twelve, holding wall time fixed requires 30 more
engines and their parallel service. The [rank bound](collective-formulas.md)
gives one plus the bit length of (5^12−1)^512 for the
two-party lower bound. At 12 binary lanes **each way**
a simultaneous dense exchange of the 14,266-bit
existence summaries takes 1,189 payload ticks at one
bit per lane per tick. Keeping the first index by
sending raw base-five sheets instead takes the same
number of ticks here. At the 12-tick symbol period
it would take 14,268 clocks. As in the
[baseline](collective-options.md#physical-and-host-costs)
there is no aggregate bandwidth saving over dense
exchange and these figures omit framing and local
computation for the alternative.

### A single tap changes the answer

In the small control delay the strobe of A by one.
The sole positive grant now fires at 353. It reaches
B at 358, just in time to inhibit the first possible
test. With the grant tap **alone** changed from one
to two ticks, B fires at 358, declares a conflict and
loses the only valid row. Both owners decode failure.
All 41 runtime reply packets on the 12 modeled chips
are identical across the good and bad cases. Even
the BUSY timestamp is valid for a different answer.
No checksum over those replies could by itself detect
the problem. A timing contract is part of correctness.

Run the same `skew_controls`, `skew_small`, `skew_plans`,
`skew_large` against the RTL and frozen functional
gates. Budget 3.8 million chip edges in each, expect
3,753,174. Keep the same local limits. Verify the
single-path version of the control, check packet
identity in replay and compare both reports to the
source results. These are finite digital tests.

## The feedback proof

[Skew.Machine.go](../../Pinwheel/Collective/SkewLaw.lean)
realizes the **same** [pair of equations](../../Pinwheel/Collective/AlternateTrain.lean)
and credit budget as the aligned array for an arbitrary
pair of layers. There is no constant-delay assumption.
[Harness](../../Pinwheel/Collective/SkewHarness.lean)
separates the programmed opportunities of a guard from
its feedback connections. An opportunity for b must
open at offset 1 when b is true. It must stay blocked
on 0, 1, 2 when b is false. In either case the later
gap is quiet. Each guard output has an independently
[delayed tap](../../Pinwheel/Collective/SkewDelay.lean)
to each receiver, with the sampled time any function
between i−1 and i.

A positive test at t or t+1 drives the guard at least
on t+5 through t+8. A negative one releases for the
same interval. Thus *every* delayed observation during
the next test at t+6 through t+8 gets the correct bit.
Each guard is ready at least two ticks before its
following test. This property survives arbitrary
composition of these layers at the same phase and
stride. It gives the first blank pulse too.

[Clearing](../../Pinwheel/Collective/SkewTogether.lean)
has a different proof. A guard already waiting at
raw u−2 has released outputs at u. Staying quiet
through the rest of the gap also gives release at
u+1. A guard that has already finished gives both
releases. So the **second** tick of simultaneous
clearing at u is good even if opposite pulses inhibit
the first tick. The gap proof is needed only while
there is another credit to spend. No quiet gap is
assumed after the last clamp boundary.

[Assembly.fall and stamp](../../Pinwheel/Collective/SkewIndex.lean)
apply the result to the common assignment. In the
clearing interval the first BUSY fall exists, occurs
within the predicted pair of ticks and decodes to
exactly the earliest solution index. These proofs
are on Ready guard executions with accepted launches,
final HALT and quiet conditions, and the programmed
opportunity and wiring contracts. Next derive those
opportunities for the four actual clock duties and
clamps, including boundary positions. Keep the same
uncertainty on the offer and RX paths.

## The assignment under changing delays

[Wiring.result and Wiring.assignment](../../Pinwheel/Collective/SkewAssignment.lean)
now cover the staggered implementation, with the
same [specification](../../Pinwheel/Collective/AlternateAssignment.lean)
as before. The first theorem includes existence of
a fall at every echo and uniqueness of the decoded
index across all echoes. The second uses any such
observation with one participant's own returned
bits. If a solution exists, every participant picks
**the same** assignment, including ties and waivers.
The proof takes independent [Lag](../../Pinwheel/Collective/SkewDelay.lean)
values for all paths. A lag can vary at every sample.
In particular receivers on the same line may read
different values during transitions.

In these files t is the **earliest slow reservation**
(347), three ticks before the fast reservation in the
construction. The offset to T is five. The proof uses
the following facts.

* [Periodic](../../Pinwheel/Collective/AlternatePeriodic.lean)
  and [Samples](../../Pinwheel/Collective/AlternateSamples.lean)
  now serve both schedules. Certify one word's two
  possible last-bit behaviors to get all periods of
  an unguarded mask. For the duplex words the ledger
  projection now works for any low duration and
  selected input bit at the given period.
* [Driver](../../Pinwheel/Collective/SkewDriver.lean)
  includes position zero of every symbol. This matters
  at the *other* end of a strobe. The closing source
  resumes releasing on its boundary and a late opening
  source might still be released. The two shifts remove
  this possible accidental contact.
  [Masks](../../Pinwheel/Collective/SkewMasks.lean)
  proves the quiet starts, guaranteed centers, closed
  gaps and handover, with the extra tick on each
  [clamp](../../Pinwheel/Collective/SkewClamp.lean) too.
* [Offers](../../Pinwheel/Collective/SkewOffers.lean)
  checks both TX rates against those same apertures.
  [Compose](../../Pinwheel/Collective/SkewCompose.lean)
  shows that intersecting a schedule with a suitable
  permission preserves the clock guarantees and yields
  the desired program. [Links](../../Pinwheel/Collective/SkewLinks.lean)
  checks both raw guard inputs. Every delayed sample
  of every incoming guard uses the selected physical
  pin. The delay functions need not have a common phase.
* [Replies](../../Pinwheel/Collective/SkewReplies.lean)
  checks the slow reservations and input pipeline.
  Unlike the aligned version, use index j directly
  on every RX lane. All versions use the bits exported
  before a successful RELEASE.

This assumes the specified words, accepted launches,
timely service of the queues and no restart after
the designated cuts, the raw digital connections, and
a shared execution timebase including the observation of
BUSY. In particular the lag allowance applies to the
resolved signals into the guard and RX pins. It does
not include an additional unsynchronized timestamp
error. As before, the constructive allocation of
distinct output pins to physical networks is checked
by the finite layouts. Wiring in the theorem constrains
executions. It does not create a feasible layout for
arbitrary parameters or prove that every host script is
accepted.

## Digital replay

At `31f00abf`, `aperture-01` reproduced all 12 source
cases on RTL and frozen guard-03 gates. Per implementation,
95,184 control edges, 99,150 small-case edges, 2,385,180
eight-column edges and 1,173,660 twelve-column edges,
**3,753,174 chip edges** altogether. Suite reports agree
byte for byte. All fields except partition and source-only
bookkeeping agree with the original source cases. The
702-packet positive pair and 41-packet delay control above
both survive. These are functional digital models replaying
the indicated input histories. The result does not assign
a physical duration to a tick or bound a real path delay.
