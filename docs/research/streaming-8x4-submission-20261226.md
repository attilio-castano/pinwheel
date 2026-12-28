# Pinwheel 8×4 submission rehearsal, December 26, 2026

[Entry](../jane-street-8x4-entry.md) · [How to reproduce](../submission.md) ·
[Fabrication decision](status.md#fabrication-blockers)

The [December 28 guard-03 rehearsal](streaming-8x4-guard-release-20261228.md)
uses the same RTL and its own layout, timing, reset and power evidence.
This December 26 record describes the protected fallback.

## Decision

Keep the [November reference](streaming-8x4-ttihp27a-acceptance-20261115.md).
The filled GDS has SHA-256
`d4cd48f0919ac47ec4b2ceb061bc5dc6a217ce730b02b819a6b7e09d9e73c832`.
The four RTL files, LEF, netlist and GDS are unchanged. Develop and
review the submission workflow in Pinwheel. A later release can use a tag
in this repository. Only the small RTL, source and instructions belong in
Git. The [release asset](../submission.md#release-day) supplies the
physical views to the official custom-GDS action.

[Jane Street’s rules](https://blog.janestreet.com/protocol-emulator-asic-competition/#submission-and-judging)
describe custom GDS for designs that exceed the hosted hardening limit.
The reference came from a local flow with additional physical repairs.
Confirm that route with the organizers or use a separately verified
standard result. No local timer establishes the outcome of a GitHub run.
A successful hosted GDS and precheck for the public revision, the entry
and organizer selection each need their own evidence. The competition
does not require a separate shuttle purchase. See [competition](../competition.md).

## Comparisons and bounds

* Could a fresh checkout reproduce the entry without the old worktree?
  Recover three pinned physical views from the [verified recovery set](local-evidence/recovery.md).
  Independently rebuild RTL, compare gates, run the public examples,
  exercise the current checker, and reopen every ZIP member.
* Could the original proofs have missed the actual synthesis or a wiring
  difference between the released netlist and the final layout? Check
  every register boundary, initialization, schematic pin, circuit pair
  and official precheck. Require deliberate errors to fail.
* Could a change in extraction explain the timing reversal? Cross the
  old and new parasitics with the same two constraint sets. Compare the
  two data directions on the request and CRC shifts seen in the demo.
  Switches in a functional model alone cannot establish hold slack.
* Can an unmodified current Tiny Tapeout build finish from these sources?
  The [November stock run](streaming-8x4-tt-clean-harden-20261115.md)
  stopped at detailed route. Use the December support files, stock template
  and default seed and settings from the resolved configuration. Allow one
  offline 4-CPU, 6 GiB job up to 23,400 s including a half hour beyond the
  hosted limit. Stop on completion, failure or timeout. Preserve the last
  complete routing iteration and terminal status. Never substitute a new
  layout for the checked reference.

All native layout and timing runs share one exclusive lock. The isolated
precheck uses at most one CPU and 6 GiB per KLayout process. The separate
antenna and LVS passes have 900 s each. The shift and electrical probe
covers two sets of nine cases, each single-threaded with a 120 s limit
and 1,800 s total. The final
rehearsal requires a clean commit, fresh output directories and independent
receipt verification. [Local instructions](../submission.md#rehearse-a-clean-commit)

## Frozen release

The [manual workflow](../../.github/workflows/ttihp27a.yml) pins the
[TTIHP27a action](https://github.com/TinyTapeout/tt-gds-action/tree/cb8b42247b1281559588339aa31dc0229e10a273),
[support tools](https://github.com/TinyTapeout/tt-support-tools/tree/18d837117bb87eb958fb0bd8702b498aed1652f7)
and the [IHP revision](https://github.com/IHP-GmbH/IHP-Open-PDK/tree/e73adb4045731ddec21634146d536380057f6a26).
The outline, public interface and two functional cell models match the
release. Local rehearsal uses upstream Python, the reviewed decks and
bounded native invocations. The hosted workflow will use its own Ubuntu
and Nix runtime.

The local precheck passed ten checks. The pin-label, main and zero-area
reports contained zero markers. All 332 main categories were present.
Conversion with KLayout 0.30.12 preserved the 48-cell inventory, geometry
across 19 layers and 243 labels at zero coordinate tolerance. The ZIP
`pinwheel-ttihp27a.zip` reproduced with SHA-256
`db054c6679ba4e47a9af8f673c5080c2bf5a96955ca3a3a80a94898e7c6b0f70`.
It also recovered the same three views as the original rehearsal bundle.
A separate preview has no GitHub identity. Offline controls rejected the
preview as hosted evidence, mismatched commit and run, and a missing deck.

Two fresh local clones produced this ZIP. The first ran the original
source, behavior, precheck and package gates at `d11ed9ff` in 7,363 s.
The second used newly provisioned dependencies at `097429aa` and added
the peer demo, DC readback and 72 timing cases in 7,850 s total. An
independent invocation reopened that result successfully. These pilots
preceded the integrated register proof, transistor checks and current
extraction. Their reports below are byte copies from the separate clones.

### Comparing a future release

The [download check](../../scripts/submission_downloads.py) requires one
successful manual run on the rehearsed commit. It rejected an ordinary
[green CI run](https://github.com/attilio-castano/pinwheel/actions/runs/49366995423)
even when given its correct commit. The GitHub CLI retrieved the same
shuttle index as the verified ZIP below and the same actionlint archive
as the prepared tools. The upstream `ttihp27a` tag resolved correctly,
but has no separate GitHub release. The KLayout v0.30.12 release passed
both the tag and publication checks.

An offline fixture supplied the GitHub identity and responses. The ZIP,
three Tiny Tapeout reports, test XML and Linux simulation outputs came
from the local runs. The comparison rejected a truncated pin trace, an
altered XML file, the wrong run, changed OASIS bytes, a different sensor
pulse count and a changed release link. This exercises the download check.
It cannot establish that Pinwheel has a successful hosted run.

At `7d13a875`, Ubuntu 24.04 and macOS both passed all 126 portable
tests. The Linux RTL and gate traces and the simulated converter
results matched macOS. The fourth offline comparison used the Ubuntu
test log and both Linux pin traces. The broader macOS suite reported
3,301 tests with 48 skips and no failures. A native Linux run passed
all 21 process supervision checks, including the two Linux-only cases.
The other skips need historical evidence, earlier template and support
inputs or the separate SRAM libraries.

### Which circuit did we check?

1. The Lean audits cover the foundation and the overlapping Witness
   library. The four generated files match the original release bytes.
   This is a regeneration check, with no general theorem about CIRCT.
2. [Yosys and ABC](../../scripts/submission_equivalence.py) check 6,039
   present-state pairs, next-state functions, clocks, resets and 24
   outputs for arbitrary binary values. Both designs converge after an
   inactive rising edge. The correct default instruction, empty-slot
   widths and sampled CSn/SCK matter. Four inversions and two incorrect
   all-zero reset expectations were detected.
3. [Pin comparison](../../scripts/submission_connectivity.py) connects the
   proof netlist to the private LVS schematic. It checked 98,904 instances,
   124,098 signal terminals, 197,808 supply terminals and 78 individually
   isolated outputs. Swapping clock/data, reset/data or supply/return on
   the worst hold register was detected. The eight unused `uio_in`
   ports are preserved. [Strict-port transistor LVS](../../scripts/submission_layout.py)
   matched all 39 circuit pairs and the current foundry antenna deck
   cleared all 23 categories.
4. The [behavior replay](streaming-8x4-jane-street-behavior-20261115.md)
   matched 509,678 positive edges in 35 cases and caught the one-clock
   sampler change. Four separate suites covered 41 host and protocol
   boundaries. The four successive programs matched over 22,323 edges.
   The new [HX711 example](../jane-street-8x4-entry.md#a-protocol-added-after-layout)
   changes one instruction to correct the next gain while leaving the
   measured value unchanged. These are functional simulations.

### Slow conversions

An early sensor example imposed a 32-exchange polling limit on the host.
At the example clock of 4 MHz, that limit expired in about 2 ms, before
even a 12.5 ms conversion. The normal example now uses the host library's
default budget. A separate control deliberately expires the short budget,
leaves the bus idle while the chip continues clocking and resumes the same
request. RTL and released gates returned −144745 with one start, 25 rising
edges and the first rise four clocks after the peer signalled ready.
The [example](../jane-street-8x4-entry.md#what-if-the-host-stops-polling)
also tests a bounded wait implemented on the chip.

With continuous host polling, the 50,000-clock delay required 212
transactions on each of RTL, frozen gates and fresh stock synthesis.
The RTL test also completed delays of 200,000, 400,000 and 1,600,000
clocks. Even at 400 ms the first rising edge followed readiness by four
clocks. These are fixed digital delays. They say nothing about noise,
settling accuracy or the sensor's performance.

For the two-read control, the peer stayed on the pins across the next
program upload. Its first 26 or 25 pulses selected different digital
test values. Both runs first returned −123456. An identical second
program then returned −32 and +128 respectively. The peer made that
choice from the preceding edge count. The three simulations matched
on the entire sensor report, including both starts and the four clocks
from the next ready edge to PD_SCK.

### Stock synthesis

The current [standard template](https://github.com/TinyTapeout/ttihp-verilog-template/tree/3b87b05b738e62103995470f655c4d218d6407fb)
and LibreLane 3.1.0 produced 42,493 cells including 5,799 flip-flops.
Two builds matched netlist SHA-256
`65ac1d746b98d5232edb7b00bb4f89ab9d3eb77b82e48defc0dad4f8a7309dc3`.
All positive public traces, four uploads and sensor checks passed.
The [separate proof](../../scripts/submission_projection.py) pairs 5,794
bits directly and relates three phase bits to five one-hot bits.
Of the remaining RTL bits, 33 are unconstrained, 197 remain zero and 12
repeat other state bits. The proof checks initialization and preservation
of this relation. Removing the low transmit-shift invariant breaks the
next projected bit. No conclusion about a new route follows from this
synthesis check.

### Stock routing

The standard build was still in detailed routing after six hours on
this Mac. It used the same four RTL hashes as the reference, regenerated
at `87738829`. [Reproduction](../submission.md#separate-standard-flow-build)
uses the current 8×4 Tiny Tapeout template and LibreLane 3.1.0. The
resolved configuration specifies 60% placement density, a 30% global
routing adjustment, a Metal4 routing ceiling and up to 64 detailed
routing iterations. The container had four CPUs, 6 GiB and no network.

After clock-tree synthesis, repair added 6,156 hold buffers and reported
a 15.2% area increase. The global router disabled six clock routing
rules to reduce congestion. It finished with 49,188 units of overflow,
48,149 on Metal3. Antenna repair inserted 150 diodes. The detailed
router then reported the following marker counts. Pass numbers below
start at one. Count only complete `DRT-0199` records. The last progress
line of a pass can disagree with the completed count.

| Completed passes | Markers |
| ---: | ---: |
| 1 | 121,197 |
| 5 | 19,718 |
| 8 | 10,756 |
| 17 | 2,236 |
| 18 | 5,472 |
| 20 | 1,418 |
| 32 | 390 |
| 42 | 228 |
| 46 | 192 |

At 21,616.54 s by the host clock, pass 43 was in progress. Pass 42 had
190 shorts and 38 spacing violations. The six-hour observation includes
the running execution receipt and the length and digest of the log at
that point. Its first 1,538,481 bytes matched the retained log.

The runner reached its 23,400 s limit during pass 47. The last complete
pass had 158 shorts and 34 spacing violations. Of those shorts, 125 were
on Metal2, nine on Metal3 and 24 on Metal4. The time limit stopped an
unfinished job. It cannot tell us whether more iterations would converge.
All 272 staged inputs matched their original hashes, the worker was gone
after cleanup and the candidate reader refused the incomplete run. There
was no final GDS to check. The marker counts describe this new build
alone. The frozen layout separately passed local precheck.

This measures local runtime. A GitHub runner may behave differently.
The [official rules](https://blog.janestreet.com/protocol-emulator-asic-competition/#submission-and-judging)
describe a time exception. The [frozen design](streaming-8x4-hold-cap-trial-20261107.md#changes-and-physical-scope)
also has physical repairs. Confirm that combination before filing.

## What changed in the timing result?

[Regenerating the three parasitic networks](../../scripts/submission_extract.py)
with the earlier OpenROAD and December LEFs reproduced every SPEF byte
except its date. The newer OpenROAD changed total capacitance on
25, 25 and 26 of 41,787 networks in MIN, TYP and MAX respectively.
The largest change was 0.3962 fF. Holding the new analyzer and stock
constraints fixed, changing just the SPEFs moved three individual
hold checks across zero. It did not explain the larger timing reversal.

The [OpenSTA replay](../../scripts/submission_timing.py) covers 6,051
endpoints for setup and hold plus 12,078 clock pulse checks per case.
The first six rows use the archived timing tools and parasitics. All
nine baseline logs matched their original hashes. The last two rows
use the current tools and fresh extraction. Each figure is the worst
margin or largest violation count across nine cases of the **frozen**
layout. All extraction uses provisional five-layer rules.

| Assumptions | Setup (ns) | Hold (ps) | Maximum failing hold endpoints in one case |
| --- | ---: | ---: | ---: |
| Original at 50 MHz | +1.555 | +31.572 | 0 |
| Original at 4 MHz | +231.555 | +31.572 | 0 |
| Increase uncertainty from 200 to 250 ps at 50 MHz | +1.505 | −18.428 | 84 |
| The same increase at 4 MHz | +231.505 | −18.428 | 84 |
| Apply only the stock 5% derating to the original | +0.564 | −17.099 | 5 |
| Full stock LibreLane 3.1.0 constraints | +0.514 | −56.681 | 4,292 |
| Current tools and original constraints | +1.534 | +31.644 | 0 |
| Current tools and full stock constraints | +0.493 | −56.632 | 4,290 |

The clock period change left every hold slack unchanged. Under the
archived analyzer and stock constraints, varying only the hold uncertainty
to 200 ps left three failing endpoints and −6.681 ps worst slack.
At 180 ps all three passed. These are sensitivity experiments. There is
no authority for relaxing the clock budget. See the [timing intake](streaming-8x4-hold-cap-timing-intake-20261114.md).

### Reply controls

Across all nine current stock cases, 4,293 distinct endpoints have a
negative minimum. The corresponding worst paths give 4,298 distinct
pairs of launch and capture registers, including 4,000 self-feedback
pairs. Other paths into the same endpoints could also fail. This
enumeration records the worst path per endpoint and case.

The [reply analysis](../../scripts/submission_reply_hold.py) traced the
actual data mux, enable clamp and controlling pins for two groups,
including the three largest deficits. It checks the functions against
the Liberty file used in the gate proof. Yosys proved the following
invariant from an inactive rising edge and showed that the register
equations preserve it for arbitrary subsequent binary inputs.

* An active host transaction implies phase 0.
* An odd reply CRC count implies phase 4.

When the chip is enabled and out of reset, a change to any logical
reply bit leaves the low CRC count bit at zero both before and after
the edge. That input blocks the mux on 51 paths into the cached reply.
A change to any cached reply bit likewise leaves the host active bit
at zero, blocking 193 direct paths into the response register. When
inactive, a separate gate clamps these destinations. Removing the
invariant breaks both implications. The two representative source
bits can change in states admitted by the invariant.

This argument assumes settled logic, stable external enables and clean
register transitions. It covers only the checked branches. It does not
establish physical delay, freedom from glitches or a safe timing exception.

### Shift paths

Are any of the short paths active during a normal session? A
[second monitor](../../scripts/submission_shift_hold.py) replayed the same
22,323 public edges on the release netlist. It observed the source Q,
the next source value, the destination D and all three control inputs
before each rising edge and after settling. The first edge initializes
the circuit. Every later observation had a binary value. The external
trace stayed byte-identical.

The numbers below are minimum hold slack in ps across nine current
corners for each direction. The probe checks the actual launch, three
intermediate gates and capture pin. At each endpoint the worse of the
two directions matched the independent whole-design minimum.

| Frontend data path | Direction | Launches selected before edge | Also selected after | Original | Stock |
| --- | --- | ---: | ---: | ---: | ---: |
| Request bit 13 → 17 | Rise | 428 | 0 | +94.963 | +8.715 |
| Request bit 13 → 17 | Fall | 387 | 0 | +53.239 | −33.390 |
| CRC work bit 28 → 32 | Rise | 0 | 0 | +111.352 | +9.705 |
| CRC work bit 28 → 32 | Fall | 2 | 2 | +101.447 | −1.745 |

For the request path the select changes too. A zero-delay simulation
cannot say which arrives first. For the CRC path, edges 2,976 and 13,329
both launch a falling transition with the three controls at `100` on
both sides. The destination input changes from one to zero. The stock
hold check for that direction fails in the MAX parasitic, fast cell
case. A blanket waiver of these paths would discard a transition the
demo actually exercises. Neither observation confirms a physical race
or changes any timing exception.

All 54 slew, capacitance and fanout reports across the 18 cases had
limits and no violations.
The tightest margins were 0.556478 ns for slew and 3.607 fF for
capacitance. A clock buffer drives eight loads at its limit of eight.
These are library and constraint checks under provisional extraction.

## Local shuttle configuration

The [public December 25 shuttle](https://github.com/TinyTapeout/tinytapeout-ihp-27a/tree/3c66f7c4593b62ca7990b1f4016b801352a6e5d4)
now supplies a placement experiment that was unavailable in November.
The [submission check](https://github.com/TinyTapeout/tinytapeout-ihp-27a/blob/3c66f7c4593b62ca7990b1f4016b801352a6e5d4/.github/workflows/project_submission.yaml)
runs the configuration tool on `ihp-sg13cmos5l-36.yaml` and checks
changed OASIS files. Its support commit `a329b99e` and PDK `04d45a14`
differ from the action's. The precheck and CMOS5L support trees match
by Git tree ID. The KLayout DRC tree and layer file also matched. The
technology LEF differs on a Metal1 rectangle for `Via1_DC2L`. Both
describe the same `viaTop1Array` rule. KLayout 0.30.8 converted the
staged OASIS back to GDS. Its 48 cells, 19 layers and 243 labels matched
the frozen geometry at zero coordinate tolerance. The round trip ignores
duplicate shapes and format properties. It does not run the hosted job.

The [offline check](../../scripts/submission_parent.py) configured two
isolated copies of the shuttle. The control placed 51 macros and produced
164 index records including the individual microtile projects. Adding
only a local Pinwheel fixture produced 52 macros and 165 index records.
Four existing projects moved. None was lost or replaced. A second test
pinned the original placements and invoked the same placer on the extra
module. All 51 original placements stayed intact.

| Placement | Grid position | Mux, block | Orientation | Leaf lower left (µm) |
| --- | --- | --- | --- | --- |
| Automatic | 17, 14 | 3, 14 | FN | 2750.88, 2668.68 |
| Existing positions fixed | 1, 15 | 1, 17 | FS | 707.52, 3462.48 |

In both placements the [multiplexer](https://github.com/TinyTapeout/tt-multiplexer/tree/7c96bba11fcc9f0926e276c397cb2293961ed35d)
uses the 1724.16 × 710.64 µm outline and a neighbouring
`tt_pg_1v5_hp_4` power switch. The generated wrapper on the automatic
placement selected Pinwheel at local address 110. Yosys read the actual
staged gate interface. All 43 connections and the power switch control
matched. The [negative controls](../../test/test_submission_parent.py)
detected all 946 pairwise wire swaps. Simulation through that wrapper
matched the 446,460-byte public trace over 22,323 edges.

The upstream tool warns that the fixture has zero cells because the
custom action omits its synthesis statistics. This check uses the actual
netlist for ports and simulation. It never infers area from that warning.
These addresses have no standing outside the experiment. This first
test starts at the selected wrapper. The next one includes the selector.
Neither simulates power-up, the full routed parent or a board.
[Reproduction](../submission.md#check-placement-on-the-december-27a-project-list)

### Address selection

The [selector test](../../scripts/submission_selector.py) asks whether
the four-upload trace survives a real controller and row multiplexer.
It uses the **fixed** placement from the preceding experiment. The
upstream generators produced the matching header and user wrappers.
The top-level wiring is RTL. The controller and row multiplexers are
gate netlists from [run 98](https://github.com/TinyTapeout/tinytapeout-ihp-27a/actions/runs/51764353844).
The gates at address 49 are the released Pinwheel netlist. All 51 other
user blocks drive unknown digital outputs so a leak can spoil the test.

The first simulation failed with unknown outputs on an empty address.
The stock tri-state cell models sent high impedance through a Verilog
`buf` primitive, producing an unknown. Tiny Tapeout’s own
[mux test](https://github.com/TinyTapeout/tinytapeout-ihp-27a/blob/3c66f7c4593b62ca7990b1f4016b801352a6e5d4/verilog/dv/mux/Makefile#L74-L81)
replaces six output buffers with continuous assignments in a private
model copy. The same change here leaves the original files intact.
Pinwheel uses none of these cells. The ordinary leaf gate tests still
use the unmodified models. Icarus reports two bidirectional connections
on the shared tri-state buses.

A first test with the other slots tied low reproduced the public trace.
The checked version regenerates all 52 wrappers, then advances the
10-bit selector through all 1,024 codes. Pinwheel’s enable and power
switch request were low at every disabled observation and high only at
49 when enabled. Empty slot 47 read zero. Slot 48 returned unknowns as
intended. Repeating the test with the original model must fail at the
empty slot. After a selector reset and 49 increments, the same four
uploads matched the 22,323-edge trace byte for byte. The sensor test
also matched the direct leaf simulation, including both reads and the
paused host.

The internal probes observe the two select signals. Application
data comes through the digital side of the pad interface. These are
settled samples in a functional simulation. They exclude the pad cells,
unrelated project logic, rail sequencing, routing delay and selection
glitches. Address 49 is specific to the local fixture.
[Reproduction](../submission.md#exercise-the-december-controller-and-row-multiplexers)

## Power evidence

The [DC reader](../../scripts/submission_power.py) recomputed the joint
supply and return loss at each of 98,904 instances for each of twelve
archived cases. The largest loss at one cell was 42.369 mV at
`clkbuf_0_clk` in the UART case. The highest current on covered edges was
85.72% of the corresponding table value. Of 8,745,816 edge observations,
1,140,396 fell outside the tabulated widths. This reads preserved DC
exports. There was no new power solve. The [parent contacts, shared
impedance and transient limits](streaming-8x4-hold-cap-parent-attachment-20261115.md)
remain open.

### Power connections in the December shuttle

[Tiny Tapeout run 98](https://github.com/TinyTapeout/tinytapeout-ihp-27a/actions/runs/51764353844)
built the December 25 parent **without Pinwheel**. The control
`modules_placed.yaml` matched that job byte for byte. Its 164 index
rows matched after replacing the local repository URL on the generated
microtile groups. The four public ZIPs matched GitHub's SHA-256 digests.
The job is evidence for this control. It does not give Pinwheel a
successful hosted build. [Reader and inputs](../submission.md#compare-power-connections-to-a-built-shuttle)

The [parent power script](https://github.com/TinyTapeout/tt-multiplexer/blob/7c96bba11fcc9f0926e276c397cb2293961ed35d/ol2/tt_top/odb_power.py)
connects each switch's VPWR input to the shared supply. Its GPWR output
feeds the leaf VPWR. The return is common. The digital test covers 48
existing macros with the same VPWR convention. The other three name
their supply VDPWR and remain outside this comparison.

The [reader](../../scripts/submission_parent_power.py) transformed the
macro and switch LEF pads using their placed orientations and the actual
horizontal grid. The predicted array centers and via types matched the
DEF on all 1,590 contacts, including 492 switched leaf contacts and
828 leaf returns. Each corresponding instance occurred once in the
filled TT2701 OASIS. The named via cells had the expected TopVia1 cut
positions, sizes and rectangular landing shapes. All 58 switched
straps and 210 central global segments matched the OASIS.

For the local **fixed** placement, the four-row case of the
[upstream routing rule](https://github.com/TinyTapeout/tt-multiplexer/blob/7c96bba11fcc9f0926e276c397cb2293961ed35d/ol2/tt_top/odb_route.py#L879-L922)
uses eight switched straps. Each is 27 µm high, with 79.38 µm pitch.
They would span X = 700.470–2421.310 µm. The frozen GDS contains
the named Metal4 LEF rectangles in both pin and drawing geometry.
Each rail has 35 continuous vertical stripes after merging redundant
rectangles.

| Proposed contact | Arrays | TopVia1 cuts |
| --- | ---: | ---: |
| Leaf VPWR | 280 | 17,360 |
| Leaf VGND | 315 | 8,190 |
| Switch GPWR output | 8 | 992 |
| Switch supply | 9 | 351 |
| Switch return | 9 | 117 |

Each proposed strap could grow by 5.190 µm on every side before
overlapping existing TopMetal1 in the filled control. A 6 µm vertical
shift of the first strap produced an overlap as expected. The reader
uses square expansion on the 5 nm grid. This is a geometric clearance
measurement, with no DRC or electrical inference.

All observed switches were one or two rows high. The four-row result is
a projection onto the existing parent. It assumes unchanged global
straps and reuse of observed via cells. It does not route the enlarged
shuttle or establish switch resistance, current capacity, supply loss
or timing. In particular, the control's final SDC applies 250 ps
uncertainty to a 10 ns **virtual** clock on the wrapper. It provides no
same-edge hold budget for Pinwheel's internal clocks.

## Receipts

Selected private reference runs below use paths relative to
`build/readiness/20261226/`. The [reproduction guide](../submission.md)
uses fresh names. Its combined runner records the Git commit, command
durations, outputs and a separate check of the completed attempt. These
individual studies span several commits and do not certify a future tag.

| File | SHA-256 |
| --- | --- |
| `prepared-01/prepared.json` | `8f5851ace2792b7bd659d132d883a5a7499246e90390bfa49386848f5c664311` |
| `clones-01/rehearsal-01.json` | `cb33cae0dd2c591d8550d9791a93a2d0ee218311f069cbcdfd537151f520a14c` |
| `clones-01/full-02.json` | `e86a2402fdf9246c78e6908a081e09a241d2aa90cbd7e6ab7cb0392eb6fa4ccb` |
| `precheck-02/precheck.json` | `7545af86c6941db75d034c1a395f776bbeaf33e0e91956698f65b1ae3e887ee0` |
| `package-01/receipt.json` | `815c2188a2fb69bc061ba987dde78e749932008f06158c136402120574cfd7e4` |
| `compare-fixture-03.log` | `3f67758b4183f9cd841982cfe13142fce740ca33e3e5166a888c499391251564` |
| `equivalence-05/report.json` | `2cec97e49342c62b3b41271073760ba5c1a10e65fcbbdaa5b2f140dedc4e925d` |
| `layout-bind-01/readback.json` | `c100a975415ff79a1b920e8fcf30705fcb89b4b6ead1390feec64a083f0e192f` |
| `layout-current-01/verified-after-reader-review.json` | `122b2681b817504bd0379a4b2487d2b022cf19c83ef7ddb7d723e2e87b791b97` |
| `hx-pair-03/report.json` | `8f9682d41870aebcdccbf849bb929fb84459b42cc5fadb23b98d24f5b2f3a633` |
| `ubuntu24-entry-02/build/entry-demo/hosted/report.json` | `3d136c6befe91c43e2e4bfb5c1502b915e2b72edd8530433b7af76f0bf6f4f4c` |
| `hx-wait-01/report.json` | `e80a7789e38e628f8a9165540b5bfd12711bde204a9890c48fc2a8e1ffc439d9` |
| `hx-follow-01/report.json` | `a4b1ad170a6b26c938eda24a2082f64e563f3c5cada946b3e92a2bf3815f84ca` |
| `hx-follow-stock-01.json` | `ddc17591ee1ec0b76f1357e563e131ae3ac3c8630820f0d5a83e676f06cd1ce8` |
| `hx-poll-01.json` | `3de09fa646578cffe36bd275e7ef5a2fb1d520e699490f6ccc27b0714030b69c` |
| `hx-projection-01-frozen.json` | `cc1f9099bff8c229346dab16f69033d8840ef9f69c7147c8e1fdb57966005b64` |
| `hx-projection-01-stock.json` | `bb0b3e3684ffd06e498dc32492dded7d164dab2dd16afd87d4b4e90fe5065c80` |
| `ubuntu24-entry-04/build/entry-demo/hosted/report.json` | `aa617a9dfa881566ab1d79bbb2387f7c76c8553254f1b98f0f47d4be34b67bf5` |
| `stock-synth-02/execution.json` | `7e9d9948e93f49daab58abffda9c570809a3a64e9a38ca3ad7827027232e6d3b` |
| `stock-synth-02/wire-synthesis/comparison.json` | `5805f20b847eaacf940047002b0e55512c8552d09c49052b5fd2a2cd548002b2` |
| `stock-proof-02/report.json` | `b459b611de04a61eacbb81e4e3c21772df57aa36dda33b574c027843c668714c` |
| `power-01/readback.json` | `bc99f09a2416781cec1cd4b456a6f77eb566a878af4d90fead296c61d3339ca5` |
| `timing-03/verified-after-reader-review.json` | `1d9ba8efaa0d569ab870775f0831fdcc198eb621cf4ce13009ed545f7806cda5` |
| `extract-ref-01/readback.json` | `af8159f22977fffcb7ebd492b8a84596d20689a060b48c451b7fe1d487e045c2` |
| `extract-current-02/readback.json` | `66a8e2222f983db8a41b8473eb0684f0fdbbff64ed141e5a538095982f9a529b` |
| `extract-current-02/timing/readback.json` | `4532bbd8b09f0138b3bdcd303bb4ce95a664c2d6ac227773892a21c8d59b3632` |
| `reply-guard-02/report.json` | `40d705b8aaa248f89952bff2643a132af49e02bd6f5cf1b00bd3c6c796dd5abe` |
| `shift-hold-01/readback.json` | `60fc6cce6d32a14efbde56ff85bd86df7072e692fa4cce3a958056884b2f347b` |
| `parent-deps-01/prepared.json` | `a153d3e7b51be010a4775e4bc4fca7914587c352207c5f6718fc2fffd441a2ea` |
| `parent-check-02/report.json` | `7c7fbcad722e34835f23aac5352cec8a729c3f6373d562b6007adbab6af90f5a` |
| `parent-check-02/geometry.json` | `375402084b010fb9516b7bbdd0ce29f7545d3d61f432c318116e16c34f0a7e29` |
| `parent-check-02/packed.json` | `c538031a2bafa749c264a7125e181ef8b5f64b4863517ec978ccdcc0d732a79b` |
| `parent-check-02/control.json` | `a2fb724131fd288e18042b4072691767a4540b6956654fd9cfa32437c8055c38` |
| `parent-check-02/added.json` | `2b7d15b9e751ec5c0f69306fd3c61c7384d4c6efed3a14dc08dde644194ab7ff` |
| `parent-check-02/fixed.yaml` | `d8dfd6424239fd43632de9d706402b1feeeaeea1dfb3e7afb30b2b3bb4769fa9` |
| `ubuntu24-entry-05/build/entry-demo/hosted/report.json` | `de6a534626831ffe0981c99233be6975fabbf327017e01ac2e121aced8b909e5` |
| `parent-power-03/report.json` | `d0cc909dbce8f08fea1bb11aa83155cd0035e4ba3b085158e6f53d99655c3c5f` |
| `parent-run-98/macros.zip` | `820ec68a174790d3a0ddb687e306e3cd07a13c456b03f198961803e66cda112b` |
| `parent-run-98/foundry_submission.zip` | `9815e36c9c0193d74107e62fc0c95f3d4048cb132d9a4e77c13e375da0275c50` |
| `parent-run-98/GDS.zip` | `5af059cecc9722977398d02201c63ae31373754823e7748bdd122285aecc4c82` |
| `parent-run-98/shuttle_index.zip` | `d52a3bc39ed8d9c49f511e1eb16a53e582879d377e94bcbffbc4d5703d10d653` |
| `selector-05/report.json` | `ed9c22a267a0ab7169624c547590dc89fdf8c35024f40a4f05a0f6ce5d73df5d` |
| `selector-05/original-select.log` | `5786bd71406f147d93afe22de169aca59b08aa193ec08c2c7e3893dcb1908a57` |
| `selector-05/selector-select.log` | `5592c2073028f06e81a4c69c20b41679c9b5aac55bd4e612b741ffaabb87e725` |
| `selector-05/selector.bin` | `a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c` |
| `stock-six-hour-01.json` | `71e64a659c7a189e2b6b3f1490ae24193440c9aa7863bc787979608eb2475eed` |
| `stock-full-01/stage.json` | `7614b881340c56231e49de8ba44ec1cbeacc02ac8a4223f16b5745132761f152` |
| `stock-full-01/provenance.json` | `823aab8ab41d798c0d687e8d66dae3a5147722d6df583a88e0d9e943d6d24190` |
| `stock-full-01/project/runs/wokwi/resolved.json` | `e3baef74adafb8e7db9a2cd863195219a37a64f41f16a337ed9891b49f8858e4` |
| `stock-full-01/project/runs/wokwi/39-openroad-globalrouting/openroad-globalrouting.log` | `ff13eeedeb607b68001ac350e0b72402a670265cd3ec39610b52f64b25f9ed54` |
| `stock-full-01/execution.json` | `ee8d1f22eeec14f0ab9ff6db7128cc0c9bfced301046495b7d1612e5ad09b016` |
| `stock-full-01/harden.log` | `d1af6a74512fbb1ee2f7eef753735c601d31fb077121ca5a7e09b7f76a903969` |
| `ubuntu24-entry-06/build/entry-demo/hosted/report.json` | `de6a534626831ffe0981c99233be6975fabbf327017e01ac2e121aced8b909e5` |
| `ubuntu24-entry-06/build/portable-tests.log` | `b7a21ae49e7d959762f1ee6972ec467ac13f3d1f2c04827bf85262fe98a5f8b2` |
| `compare-fixture-04.log` | `3f67758b4183f9cd841982cfe13142fce740ca33e3e5166a888c499391251564` |
| `linux-process-01.log` | `e2fbef78c4934e0e9fc9c61b70247af25f2f5453f62253adc53a08df1478faf7` |
| `unit-with-tools-03.log` | `7f33d2f20b9bd63a6a98c4fa0edadb0f25507d0a0f4c4600a08bf2b7205a41e2` |

### Failed attempts and controls

* The first gate corpus attempt stopped on a model revision mismatch
  during development. The rerun used the actual Ciel revision and
  checked both model hashes. Ubuntu 24.04 Icarus 12 passed the RTL demo
  but left the IHP delayed state pins undriven. The second Ubuntu attempt
  used the pinned OSS CAD Suite. It passed with unmodified models,
  matching the macOS results. A later run needed an output directory
  outside the read-only source mount. With this corrected, the fourth
  Ubuntu run passed the portable tests and repeated the sensor and trace
  checks on the staged netlist. Both results matched macOS. The Linux
  tests were offline.
* Early equivalence attempts exposed an unused library clock gate and
  wrong all-zero reset expectations. The checked Boolean networks require
  every used input and output to resolve. The first stock projection
  overestimated the unconstrained bits. The final control removes the
  same low shift constraint at both ends and detects the next-bit failure.
* The first current extraction attempt encountered a removed OpenSTA
  command. The replacement checks pulse coverage via `report_check_types`.
  Early archived timing readbacks flagged period-dependent single-precision
  rounding and an extra launch field. The long-period arithmetic tolerance
  changed by half a float step. The sign checks did not change. The reader
  now compares every raw hold slack across periods.
* The first native layout job completed both decks. The host reader
  expected a JSON object for an array of calls. The corrected readback
  verified the ordered invocation list and the original raw report hashes.
  The first stock staging attempt lacked a Cairo lookup path. That path
  now stays local to the stock command.
* The initial selector run stopped on unknown bus values. With the
  documented tri-state workaround, the first reader incorrectly rejected
  Icarus's normal end-of-input line. The subsequent test checked that
  specific message and reran the trace. It then repeated the full
  address sweep with unknown neighbouring outputs and an empty slot
  as a control.

### Custody

Keep the verified originals, the separate recovery volume and the old
physical worktree protected. The local inputs, private CDL, tool installs,
pinned CAD images, scratch clones and full logs are outside Git. A release
ZIP can recover the logical and physical views. It cannot recover the
private schematic or replay the timing and DC audit without the original
evidence. A new machine still needs a tested CAD installation. Keep the
new receipts, failed controls and diagnostic reports through review.
After evidence preservation, the isolated build trees, repeated staging
directories and compiled simulators are cleanup candidates. No cleanup
or off-machine backup was performed.
