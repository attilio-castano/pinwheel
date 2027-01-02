# Ten-megabit serial Ethernet transmit at five core clocks per bit

**A 50 MHz core can meet a 10 Mbit/s serial PHY’s digital cadence.**
This experiment changes seven installed words on the existing engine.
The one chip sends a complete minimum Ethernet frame, including the
preamble, start delimiter and FCS, while the host refills the TX queue.
The external PHY still does line coding. Reception, collisions and
physical operation are separate questions.

The [existing SNI demonstration](../protocols/streaming-ready.md#ethernet-serial-phy-transmit)
has a different clock contract. Its `not_admits_50MHz` theorem is about
six-clock cells. It remains valid. Here the stream runs at a fixed
cadence once synchronized. A 50 MHz **core** in this example does
not imply 50 Mbit/s data or a 50 MHz RMII interface.

## Seven rows

Use the same two inputs and two outputs. The external PHY supplies
TX_CLK on input 0. Input 1 is ARM. Output 0 is TXD and output 1 is
TX_EN. Both outputs drive low while waiting. Preload 64 bits before
asserting ARM. The test asserts it at a sampled TX_CLK rise, tick 0.
Count outputs **after** the indicated core edge. A PHY rise uses the
already stable outputs just **before** that edge.

| Rows | Instruction | Timing relative to ARM |
| --- | --- | --- |
| 0–3 | Wait for ARM, clock high, low, high | Raw matches at 0, 5, 7, 10 |
| 4 | Pulse with both output levels held low, durations 3 and 3 | Eight clocks including fetch and boundary |
| 5 | Unguarded TX stream with durations 2 and 2 | TX_EN at 21, first data at 22, then one bit per five clocks |
| 6 | HALT | Both outputs low after 2902 |

TX_CLK has one or two sampled high ticks out of every five. Each
stream cell has one boundary tick with TXD low, then four ticks with
the actual bit. Bit i is presented after edge 22 + 5i, sampled at
25 + 5i, and stays valid through that edge. The last sample is 2900.
There is one final enabled boundary, then idle before the next rise.
The launch phase protects the data on both sides of the nominal rise.

## Refills and negative controls

Use nine EXCHANGE64 requests. The first fills both slots before ARM.
The next eight take 248 ticks each and begin at 138 + 320j for
j from zero to seven. Their starts are independent of data and
responses. Every response is still decoded, including sequence, CRC,
accepted count and owner tag. The final RELEASE leaves the engine free.

For the first refill the old second word enters the shifter at 182.
The next pair is admitted at 228 and staged at 229 and 230. The next
reservation needing fresh data is at 342. Admission sees the state
*before* the current edge. The earliest usable grant is 183. The
first new word has to arrive by 341. Thus the first request can move
45 ticks earlier or 112 ticks later under this service policy. A
later request must also leave room for subsequent requests. The late
controls move the second refill forward in time by 56 ticks to avoid
overlapping transfers.

| First request offset | Observation |
| ---: | --- |
| −46 | Rejected because both slots are not yet available. The simulated owner is left busy. |
| −45, +112 | Original waveform and correct FCS |
| +113 | One clock late, minimum two stable pre-edge observations, FCS still passes |
| +114 | Two clocks late, only one stable pre-edge observation, FCS still passes |
| +115 | 577 enabled rises, first wrong bit at index 65, rejected by the PHY model |

Delaying the PHY clock by two ticks starting at bit 64 also damages
bit 65. Flipping one FCS bit leaves the wire timing intact and fails
the independent residue check. The reason for checking the full wave
as well as the decoded bytes is visible at +113 and +114.

## Board assumptions

The [DP83848-EP data sheet, §4.7.13](https://www.ti.com/lit/ds/symlink/dp83848-ep.pdf#page=22)
specifies 20–30 ns high and 70–80 ns low in serial mode. TXD and TX_EN
need 24.70 ns setup and 0 ns hold at the PHY clock rise. At 20 ns per
core clock and a rise in the interval ending at the sampled edge, a
nominal bit has at least 40 ns from its launch edge and 20 ns until
the first possible change. The 15.30 ns remaining on setup must pay
for delays, clock uncertainty and any drift. These are ideal timing
budgets. The numbers require independently justified input timing and
a fast enough quad host. No pad, board, PHY, timing closure or link
test is implied by functional simulation.

## Reproduction

```sh
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag five-example --suite sni --suite sni_controls
```

The [program and driver](../../scripts/collective/sni.py) use the
existing [frame encoder](../../scripts/streaming_ready_ethernet.py)
and [serial residue check](../../scripts/streaming_8x4_ethernet.py).
Use the [collective replay instructions](collective-protocols.md#replay)
to include the guard-03 functional netlist.

## Checked from a cold upload

The Ethernet files keep their original names. Their declarations now
live in `Pinwheel.Collective.SNI`. Earlier journal entries use `Five`
for this program. That name is now reserved for the five-state algebra.

The [source schedule](../../Pinwheel/Collective/Five.lean) constructs
the commands and the 10 MHz clock track in Lean. The proof uses the
same fixture bytes as the existing six-clock example. A
[playback lemma](../../Pinwheel/Collective/Playback.lean) transfers the
source run to the public drive trace of the typed depth-two package
and links its final registers to the source state. The
[SNI.transmit](../../PinwheelWitness/Five.lean) checks the whole
script in the kernel for each of the two constant sampled widths,
starting with arbitrary power-up registers. It proves the complete
drive trace from ARM, including the four observations for each bit
and the return to idle and a released owner. These are two concrete
576-bit schedules. The proof does not quantify over host delays,
clock drift or every possible payload.

```sh
LEAN_NUM_THREADS=1 lake --no-cache build PinwheelWitness.Five
```

The `sni` experiment also emits an [independent trace](../../scripts/CollectiveTrace.lean)
from those source sessions. A single script has 1,961 upload edges
including reset and 3,641 subsequent edges. Every request and every
response on the public cut is compared, including the MISO nibble
before each edge and the drive levels and enables afterwards.
`sni_controls` uses simulation and a separate waveform predictor.

## Which input samples matter?

The clock the engine observes can differ from the clock the PHY uses
to read TXD. In the one-high script the engine needs only the following
raw TX_CLK levels after upload.

| Tick | 2 | 3 | 4 | 5 | 7 | 9 | 10 |
| --- | --- | --- | --- | --- | --- | --- | --- |
| Level | 0 | 0 | 0 | 1 | 0 | 0 | 1 |

ARM is low from −403 through −1 and high at 0. Subject to these
conditions and the fixed host script, *all other raw levels* may
change together. This is a sufficient set. No claim of minimality is
needed. The second nominal script uses a different width and has its
own closed proof.

[Dependencies.lean](../../Pinwheel/Collective/Dependencies.lean)
computes a mask from guard reads and RX captures. The induction
compares actual session transitions, with the next two masks
constraining the two sampling registers. The initial pair drops
out for a common starting state. The final two samples can differ.
The result applies to arbitrary ordinary runtime sessions.
[FiveInputs.lean](../../Pinwheel/Collective/FiveInputs.lean) applies
this to 3,641 subsequent ticks. The kernel checks the entire mask
against the script. `SNI.flexible` proves the public drive trace
and final release for any replacement bits in the remaining positions.

The `sparse` control complements each free bit up through tick 10,
then ties both raw inputs low. Its PHY model uses the original clock
independently. All 576 observations and the FCS still pass. Later
clock error at the PHY itself matters because the engine makes no
further corrections. This is a digital observation theorem, with
no model of metastability.

## The launch decision at 20 ns

The raw input at the macro need only be valid for the reads above.
In particular neither tick 6 nor tick 11 must be low. This matters
when a 30 ns high overlaps the following 20 ns tick.

The [compact observations](../../Pinwheel/Collective/SerialPaths.lean)
use the guard-03 [fixed-arc partition](streaming-8x4-lean-timing-20261227.md#what-changes-for-a-returning-bit)
at 250 ps uncertainty, 5% derating, stock driver and 6 fF load. There
are nine corners and two polarities. The [reader](../../scripts/check-sni-timing.py)
subtracts 4 ns from each stock hold slack and subtracts each setup
slack from 16 ns. This removes the stock external allowance exactly
once. Here are the worst results rounded outwards.

| Macro path | Hold credit (ps) | Setup cost (ps) |
| --- | ---: | ---: |
| TX_CLK, `ui_in[3]` to first sample | 659 | 3,253 |
| ARM, `ui_in[4]` to first sample | 443 | 2,697 |
| TXD, output register to `uio_out[0]` | 1,198 | 4,762 |
| TX_EN, output register to `uio_out[1]` | 1,181 | 4,739 |

### Acquisition

Use integer ps and reserve another 25 ps per check. Call the lead of a
TX_CLK rise at the macro over its designated core tick A. The raw pin
must stay low through the previous tick minus 634 ps, be high from
3,278 to 634 ps before the designated tick and be low by 3,278 ps
before the tick two periods later. For every width in 20,000–30,000 ps
this is equivalent to **3,278 ≤ A ≤ 20,634**. A board must establish
the pulse width at the macro, including any distortion in transit.
Require three isolated pulses with those leads at ticks 0, 5 and 10
and no other transitions in the observation windows. A single ARM
transition after a long low can lead tick zero by 2,722–20,418 ps.
Earlier reset, upload and host pin timing remain separate assumptions.

### Tracking without further reads

Use the last alignment rise at tick 10 as reference. For the PHY
observation k periods later, the time relative to tick 10 + 5k is
`−A − clock + error`. Include the disabled samples either side,
so 2 ≤ k ≤ 579. Bound PHY-to-macro delay by C and macro-to-PHY
delay by O, both nonnegative. Allow either sign of error up to
`J + kD` for residual jitter J and drift D ps per 100 ns relative
period. The model assumes the corresponding sequence of PHY rises.
A missing rise or extra pulse is a different fault.

A shift i moves the whole stream by i core periods. The new bit
starts at `(i − 3) × 20000` ps and cannot change before
`(i + 1) × 20000` ps, both relative to the observation tick. Apply
4,762 ps and 1,181 ps to both output pins conservatively and include
the PHY's 24,700 ps setup and zero hold. For any allowed lead range
a to b the exact conditions in this common envelope are

```
b + C + O + J + 579D + 20000i ≤ 30513
            J + 579D          ≤ 21156 + a + 20000i
```

[SerialTiming.lean](../../Pinwheel/Collective/SerialTiming.lean)
proves both directions, the per-path implications and the only two
possible whole-tick choices for the full lead interval. Exactness
applies to the box of times and the common rounded costs. A particular
pin, bit pattern or correlated board may have more margin.

| Shift | Row 4 word | Setup budget for C + O + J + 579D | Hold budget for J + 579D | Simulated nominal FCS |
| ---: | ---: | ---: | ---: | --- |
| −2 | 817889296 | — | Already enabled one rise too soon | Fail, 577 samples |
| −1 | 817891344 | 29,879 ps | 4,434 ps | Pass |
| 0 | 817893392 | 9,879 ps | 24,434 ps | Pass |
| +1 | 817895440 | −10,121 ps | 44,434 ps | Pass |

Only the two middle choices can cover the full interval. The pin
test measures the stable runs from the output trace independently.
A valid FCS at +1 hides a setup deficit. Moving one tick earlier
makes sense for a slow external path with tightly related clocks.
The script, proofs of the drive trace and earlier refill limits in
this study use shift zero. The other programs have simulation and
the conditional interval analysis.

As a boundary check, suppose both paths take up to 2 ns and D is
10 ps, equivalent to 100 ppm of relative period error. At shift zero
the box admits 89 ps of additional jitter. At 90 ps its earliest
last observation fails the uniform setup bound. Those are illustrative
inputs. Clock quality, wrapper and pad delay, actual loading and
host service have not been measured. Even a successful calculation
does not qualify a 50 MHz system.

```sh
lake --no-cache build Pinwheel.Collective.SerialTiming
python3.12 -B scripts/check-sni-timing.py
python3.12 -B scripts/check-collective.py --tag launch-example --suite sni --suite sni_phase
```

The portable check pins all 18 rows and cross-checks TX_CLK and the
TX_EN setup observations with the existing peer fixture. To recheck
extraction add `--timing "$LEAN_TIMING" --budget "$BUDGET_GUARD_03"`
to the timing command. These directories contain the guarded replay
receipt, GDS and original budget report with its nine TSVs. A restored
`budget-guard-03` from the local dossier also works. The GDS and
partitions stay outside Git.

## From the input track to a data window

[SerialFrame.lean](../../Pinwheel/Collective/SerialFrame.lean)
defines the three pulses and ARM transition, the sampling premise
`Observed`, and a direct substitution of raw pin levels on every
tick after upload. `Serial.realizable` constructs such a digital track
for any allowed leads and widths. The acquisition proof recovers the
seven clock levels and the required ARM interval. A kernel check
matches those obligations to the actual post-upload reads.

[SNI.serial](../../PinwheelWitness/Five.lean) is the combined
conditional result for shift zero. For any allowed inputs and power-up
registers, subject to the sampling and delay assumptions, it supplies
the public drive trace and release, all four stable observations at
each of the 578 rise positions, and setup and hold inequalities for
every TXD and TX_EN path in the table. This links the digital and
numerical results. Stability between the modeled launch edges and
the meaning of the fixed arcs as physical bounds are still assumptions.
The code does not simulate analog behavior.
