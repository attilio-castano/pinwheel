# Guard-03 release evidence, December 28, 2026

[Entry](../jane-street-8x4-entry.md) · [Rehearsal](../submission.md#guard-03) · [Timing study](streaming-8x4-lean-timing-20261227.md) · [Decision](status.md#fabrication-blockers)

## Decision

Use **guard-03** for the local competition rehearsal. Protect the
[November layout and December rehearsal](streaming-8x4-submission-20261226.md)
as a fallback with a known hold problem. Both use the same RTL.
Changes to physical timing can invalidate the parent timing and power
results even when all Boolean comparisons pass. This check therefore
uses the candidate's gates, placement, extracted networks and drawings.

| Item | SHA-256 |
| --- | --- |
| Routed database | `baf6e76b894ad1ae01b550abbd9962f2da172f1e12087bd75f0c668af66488b2` |
| Filled GDS | `2a490f4a76476430fac18d8b6589bf18379849eb423703e6b593fad4226bda27` |
| LEF | `77289d9f2a07788a588d0a740e13555e5fb616cc22a4c04ca7f5c793a34a577a` |
| Logical Verilog | `bb67b7e2eb2490981ac54c4d638b4f27794531e5851d7d77fd8857f599d246cc` |
| Private complete CDL | `d2c66ab009d8c9b5229c243f70d3f4468ff88c0d2962be5561d5bd018d348991` |
| Locally packed release input ZIP | `74d17db43ff991667c53e9900b348dbd8bb554346080b6b44640ea81e2a14cd8` |

The release manifest admits exactly one triple of views at a time.
The default `frozen` still verifies the prior inputs. The local
`guard-probe-01` ZIP restored the candidate byte for byte into
`guard-restored-01`. Attempting to restore it as frozen failed at the
GDS before creating an output directory. These are local restore tests.

## Physical build

**Where to find the design.** The release input `pinwheel-ttihp27a.zip`
contains the three matching files in `release/`. Their common stem is
`tt_um_pinwheel_streaming_ready_d2`. The `.gds` is the filled layout,
`.lef` describes the macro boundary, pins and obstructions, and `.v` is
the logical gate netlist. Compare all three with the hashes above.
The four [RTL files](../../src/) are also in the ZIP. Use
[these commands](../submission.md#guard-03) to verify the ZIP and restore
the views. The release workflow starts at those files. Reconstructing the
route from scratch also needs the historical placement and routing data.

**How we built it.** [Regeneration](../../scripts/check-release-rtl.py)
used [Lean 4.33.1](../../lean-toolchain) and CIRCT firtool 1.159.0.
The [stock LibreLane 3.1.0 control](streaming-8x4-submission-20261226.md#stock-routing)
ran on the same RTL locally and stopped at 23,400 seconds during routing
pass 47. It produced no GDS. The last completed pass had 192 markers.
That run measures local elapsed time only.

Guard-03 started from the [earlier custom route](streaming-8x4-hold-cap-trial-20261107.md#reproduction-and-custody).
We chose delay cells, buffer locations and tie repairs, then used
[OpenROAD](../../scripts/timing_route.py) at
`dcf36133a369abc8f3c5e5738cd4d82e4903c0e0` to [place and reroute](../../scripts/timing_route_worker.py)
the changes. The [last timing pass](streaming-8x4-lean-timing-20261227.md#route-at-the-site-limited-guard)
used 131 buffers and four delay cells. A final antenna diode cleared the
remaining Metal3 violation. We [re-extracted and checked timing](../../scripts/timing_measure.py)
and [exported the views](../../scripts/timing_views.py) against
`ihp-sg13cmos5l`, IHP Open PDK revision `e73adb4045731ddec21634146d536380057f6a26`.

**Local checks.** [Precheck](../../scripts/submission_precheck.py)
used KLayout 0.30.8, Tiny Tapeout action `cb8b42247b1281559588339aa31dc0229e10a273`
and support `18d837117bb87eb958fb0bd8702b498aed1652f7`.
All ten checks passed with zero markers. [Conversion](../../scripts/submission_package.py)
used KLayout 0.30.12. [Transistor LVS](../../scripts/submission_layout.py)
matched 40 circuit pairs and all 23 antenna categories were clean.
The complete schematic is private. [Gate simulation and equivalence](../jane-street-8x4-entry.md#verification)
provide separate checks. See the [tool setup](../submission.md#prepare-the-local-environment)
and [manual custom-GDS workflow](../../.github/workflows/ttihp27a.yml)
for the distinction between local and hosted checks.

### What is still open for Jane Street?

1. Confirm that the organizers accept this use of the custom-GDS action.
   The [official FAQ](https://blog.janestreet.com/protocol-emulator-asic-competition/#faq)
   describes the six-hour GitHub Actions limit. The [standard-flow control](streaming-8x4-submission-20261226.md#stock-routing)
   used this RTL locally for 6½ hours and was still routing when stopped.
   We have no hosted timeout. Disclose the local flow and subsequent
   placement, buffering, antenna and tie repairs. A concise question is
   “Does the same RTL running past six hours locally qualify for custom
   GDS, including these post-route changes, or do you need a hosted
   timeout or another build?” No answer is assumed.
2. With approval, use a reviewed clean revision of this repository.
   Rehearse that revision, publish the matching ZIP and run the manual
   `guard-03` workflow on its tag. Check the hosted GDS, precheck, demo,
   run identity and form links against the local evidence. A local pass
   supplies none of those hosted receipts.
3. Confirm entrant details, review the technical links, file the organizer
   form with approval and retain the receipt. Entry requires no tile purchase
   or separate shuttle submission. If selected, submit to Tiny Tapeout by
   its March 2027 shuttle deadline. See [release day](../submission.md#release-day).

Allocation, actual host and supply data, accepted extraction and reliability
are separate **fabrication** questions. No waiver, allocation or approval
is claimed.

## Placement and host timing

The local conversion compared 49 cells, 19 layers and 247 labels without
geometric tolerance. The parent placement tool found address 110 when free
to rearrange the list. Preserving all 51 other modules produced a different
placement, mux 1, block 17, address **49**, orientation FS. The wrapper
replayed all 22,323 observed edges. At the fixed placement the real
controller and row-mux netlists selected the design only at address 49
out of 1,024 codes. The four-program trace and HX711 controls matched the
direct run. The simulator needed the [six tri-state fixes](streaming-8x4-submission-20261226.md#address-selection)
in the shuttle models. The unmodified control failed on an empty slot.
This is a digital test with a modeled power switch.

The [pinned replay](streaming-8x4-lean-timing-20261227.md#full-replay-of-guard-03)
ties the GDS to 40 input reports. Stock 20 ns timing with 250 ps uncertainty
and ±5% derating covers 6,051 endpoints in each of nine corners. Hold went
from −56.632 ps to **+27.178 ps**, setup from +493.092 ps to **+209.649 ps**.
No stock endpoint failed. No slew, capacitance or fanout limit failed.
The [stronger independent-wire stress](streaming-8x4-lean-timing-20261227.md#one-host-decision-across-the-measured-and-mixed-cases)
at 6% fails internally by 11.692306 ps on hold and 101.551292 ps on setup.
It is outside the following contract. No host delay repairs an internal race.

* Lean rechecks 312 clock conditions with reserves of 25 ps on 198 measured
  5% cases, zero on 72 loaded 6% cases and 1 ps on 42 mixed 5% comparisons.
  With ±100 ps launch error the projected row fits at zero nominal offset.
  The remaining margins over the clock requests are **2.166 ps hold** and
  **7.541 ps setup**. The nominal offset interval on that row is
  [−5.40075105, +2433.5] ps. These are model results.
* All 12 samples on that row pass, but only 18 of the 52 locations overall.
  The common interval over the complete sample is [+137.59924895, +2297.45] ps.
  Delaying **both data and reset** by 250 ps fits all 52 modeled positions.
  No such offset is configured on hardware. The public shuttle control
  does not contain Pinwheel at this site.
* Obtain earliest and latest input delays for eight inputs and reset in
  each of three process corners. The [absolute intake](../submission.md#guard-03)
  compares those 27 intervals with 2,298 early conditions plus the 4 ns
  upper bound. Revisit the model for any change in drive, slew, load or
  clock reference. The actual clock, selection order, integrated return
  paths, pad timing and external board remain unknown.
* For repeating SPI or JTAG bits the [aperture proof](../../scripts/timing_peer.py)
  paired all 18 outgoing and 18 returning stock paths. For a five-period
  launch interval and 25 ps reserve, allow at most **31.9594006874 ns**
  from `uio_out[1]` to valid `ui_in[3]` at the macro and keep the bit
  stable through **59.3651310062 ns** after the core launch. This includes
  the two trips through the parent and the peer response. This example
  uses the stock driver and 6 fF load. It excludes first-bit behavior,
  stalls, output turn-on and asynchronous sampling risk.

## Reset and bring-up

`rst_n` and `ena` control synchronous initialization through the logic
feeding the registers. The [wrapper](../../src/tt.sv) also suppresses
dedicated outputs and releases bidirectional pins while inactive. The
[arbitrary-state proof](../../scripts/submission_equivalence.py) checks
initialization after a rising edge. Private `RESET_B` pins on the actual
flip-flops have a different job. They must stay inactive, tied high.

1. Establish the selected slot and supply, keep `rst_n` low, CSn high,
   SCK low and MOSI zero. Obtain the integrator's valid power and clock
   sequence. The simulation ramp below is illustrative.
2. With power and clock stable, hold reset low across at least one valid
   rising edge. Release in the permitted host timing window. Check released
   protocol pins, then READY and BUSY low before sending a request.
3. Use the [known sequence-zero frame](../info.md#how-to-test), check
   response CRC and completion, then upload a program. Repeat initialization
   and upload after each power loss or reselection. Check external pulls,
   levels and safe pin ownership before connecting a peer.

[The reset reader](../../scripts/submission_guard_reset.py) reconstructs
all 2,420 resistor trees at each of three extraction corners. The driver
and receiver sets match the routed inventory at all 6,039 pins. Of these
nets 1,505 serve a single load and **915 are shared**. Maximum fanout is
seven. At 6.43 fF per receiver plus wire, the worst total is 0.090243 pF,
below the 0.3 pF default. That default gives no cell-specific permission
to share a tie driver. The Liberty output is marked open drain.

The same three-load net `net10285` ranked highest for total load, coupling,
path resistance and the RC delay estimate on the shared trees. Its MAX
path reaches 487.1278 Ω. The estimate of 23.782 ps ranks wires assuming
an ideal source. We also selected `net6212`, the heaviest seven-load tree
at MAX. The transient models use the extracted branches and ground the
remote coupling plates. They substitute actual MOS receivers for the
linear pin estimates. Each contains one four-device tie cell and three
or seven 32-device flip-flops from the PDK schematic.

[ngspice 42](../../scripts/submission_guard_spice.py) with the PDK PSP
models ran both MAX trees at SS 1.08 V and 125 °C, TT 1.20 V and 25 °C,
and FF 1.32 V and −40 °C. Each run used a 10 ns linear supply rise,
100 ps input edges, the first clock at 20 ns, 20 ns period, 5 fF output
loads and D values 0, 1, 0, 1. All **120** captures agreed. The last
observed settling above 90% was by 9.3056 ns. From 19 ns onward every
sink stayed above 98.20% of nominal supply. The 90% screen is a test
criterion. Only these two trees ran with transistor models. Confirm
the tie application, ramp, coupling, temperature, noise margins and
sequencing in the integrated system.

## Power and current

The timing repairs used 9,332 of 240,957 decap sites (3.87%). The
projected power case mirrors the exact guard LEF into the fixed slot.
The public control without Pinwheel matches 1,590 contacts on 48 macros.
The projection gives 280 VPWR and 315 VGND TopVia1 landings, covering
1,470 and 770 ideal grid nodes respectively. The distributed comparison
uses all 5,215 Metal4 nodes per rail. Neither includes voltage loss upstream.

We [regenerated activity](../../scripts/submission_guard_activity.py)
by driving recorded stimuli into the packaged gates and checking every
output. The 5,681-edge reset and upload case reuses the prior stimulus.
The four-program case uses 22,323 edges. There were 131,655 signal pins
and 43 ports with zero missing activity annotations. These [new DC
solutions](../../scripts/submission_guard_power.py) use nominal 1.2 V,
25 °C, 50 MHz, typical SPEF, zero-delay functional switching and ideal
DC sources. The drop combines supply loss and ground rise at the same cell.

| Workload | Mean power | Distributed drop | Fixed-slot drop |
| --- | ---: | ---: | ---: |
| Reset and upload | 23.2932 mW | 1.014 mV | 1.071 mV |
| Four programs | 23.2162 mW | 1.013 mV | 1.071 mV |

The [readback](../../scripts/submission_guard_current.py) joins SPICE
edges, branch currents, per-cell voltages and the solver reports. It
compares magnitudes with [CMOS5L Rev. 0.2, §3.5 and Appendix A.v](https://github.com/IHP-GmbH/IHP-Open-PDK/blob/e73adb4045731ddec21634146d536380057f6a26/ihp-sg13cmos5l/libs.doc/doc/SG13CMOS5L_os_process_spec.pdf#page=19).
Those lifetime limits refer to 105 °C. These are **nominal DC screens**.

* All four cases include 100,853 instances, 79,489 cell current loads per
  rail and 719,961 geometric edges across both rails. No covered segment
  exceeds its comparison limit. The peak ratio is 6.54% on VPWR Metal1.
* **92,291 edges per case fall below the width table.** The [geometry
  check](../../scripts/submission_guard_geometry.py) finds a same-rail
  drawn path for every such edge, with minima of 160 nm on ground
  (58,564 edges) and 170 nm on supply (33,727). Those paths do not
  replace the solver's electrical widths. Current crowding remains open.
* We identified 8,505 via arrays with 36,610 cuts in the block.
  The largest rounded-up array total was 0.067795 mA versus 0.4 mA
  for a single Via1–3. The [feed check](../../scripts/submission_guard_feeds.py)
  matches all cell loads on both rails. The largest modeled cell sink
  was at most 0.018645 mA versus 0.3 mA per contact. Summing rounded-up
  magnitudes across each projected landing boundary gives at most
  0.11441 mA net injection versus 1.4 mA per TopVia1. None of these
  comparisons resolves individual contact or cut currents.

Request the actual switch, landing geometry, source and return impedances,
supply range, package, temperature and workload limits. Recheck dynamic
droop, inrush, thermal behavior, narrow conductors and individual cuts
under the accepted criteria. Small static drops do not establish those
limits or compensate for lost decoupling.

## Reproduce the engineering checks

The [normal release rehearsal](../submission.md#guard-03) can consume
the three pinned views from an existing input ZIP. The following extra
engineering replay uses retained local raw evidence. Work from the
repository root with the pinned Lean toolchain. Build the timing
executables and theorem dependencies with
`python3 -B scripts/check-timing.py` on a fresh checkout.

```sh
B="$PWD/build/lean-timing"
P="$PWD/build/readiness/20261226"
D="$P/dependencies"
python3 -B scripts/submission_guard_review.py --deps "$D" --tag guard-release-01 --verify
```

This replays the host Lean checks including the 324-pair peer certificate,
checks the 40 bound reports against the GDS replay, recomputes DC and
landing summaries, reconstructs all reset trees and checks the six
waveforms, projection, selector and demo. It does not reroute the chip,
rerun the solvers or prove the accuracy of their models. For a deeper
[timing replay](streaming-8x4-lean-timing-20261227.md#local-receipts)
use the recorded `replay-pins-guard-03` command. The exact release views
and the gate-to-CDL join are checked by the full submission runner.

### Replaying with archived inputs

On December 29, 19 of the 40 timing reports were still in the active
checkout. The other 21 had moved to the research archive. To keep partial
restores out of the original attempt directories, restore the following
files under a fresh `RESTORE/build/lean-timing/` using the verified
archive inventory. Keep the original relative paths. Use the archive's
recovery tool with an explicit path per file and check its inventory and
pack hashes against the separate index before using the bytes.

* For each missing folder in `replay-pins-guard-03/report.json` under
  `inputs`, recover `<folder>/report.json` with its listed SHA-256.
* For `grid-guard-03`, include all 11 members in the report's `files`.
* For `budget-guard-03`, include the nine `<corner>.tsv` files. Each
  digest is in `cases[corner].paths`.

This selection recovered 41 files (341,647,482 bytes). The other inputs,
including the contract, enclosure, arrival table, power, reset and selector
data, were already local. If the split changes, check the current inputs
before choosing what to restore. The selection is sufficient to recheck
this engineering review. It cannot reconstruct the entire routing study.

```sh
python3 -B scripts/submission_guard_review.py --deps "$D" --tag guard-release-01 \
  --restored-timing "$RESTORE/build/lean-timing" --verify
```

The recovered review matched the [original digest](#local-receipts-and-custody)
including the Lean launch checks, all four DC summaries, the six reset
waveforms and the selector. The original directories stayed untouched.

### Fresh electrical and selector attempts

Use new suffixes for each run. The example uses `N=10`. Use the retained
[December parent inputs](../submission.md#check-placement-on-the-december-27a-project-list)
and the control ZIPs from [run 98](../submission.md#compare-power-connections-to-a-built-shuttle).
Set `R` to a local guard-03 package and demo directory such as
`build/submission/guard-probe-01`. The guard-specific tools read the
existing `guard-03` and `views-guard-03` directories. No original data is
replaced. Run the commands serially, stopping on any failure.

```sh
N=10
S="$P/parent-deps-01"
A="$P/parent-run-98"
R="$PWD/build/submission/guard-probe-01"
T="$P/inputs/frozen-evidence/8x4-hold-cap-20261107/trial-02"
ZIP="$R/package/pinwheel-ttihp27a.zip"
export DYLD_FALLBACK_LIBRARY_PATH=/opt/homebrew/lib

"$S/parent-venv/bin/python" -B scripts/submission_parent.py --design guard-03 \
  --resources "$D" --snapshot "$S" --preview "$R/package/tt_submission-local-preview.zip" \
  --out "$B/guard-parent-$N"
"$S/parent-venv/bin/python" -B scripts/submission_selector.py --design guard-03 \
  --resources "$D" --snapshot "$S" --archive "$A/macros.zip" \
  --check "$B/guard-parent-$N" --out "$B/guard-selector-$N"
"$D/venv/bin/python" -B scripts/submission_parent_power.py --design guard-03 \
  --assets "$A" --check "$B/guard-parent-$N" --out "$B/guard-parent-power-$N"

python3 -B scripts/submission_guard_activity.py --deps "$D" --asset "$ZIP" \
  --case reset-upload --trace "$T/workload-reset-upload-02/wire.bin" --tag "guard-reset-vcd-$N"
python3 -B scripts/submission_guard_activity.py --deps "$D" --asset "$ZIP" \
  --case demo --trace "$R/demo/gates.bin" --tag "guard-demo-vcd-$N"
python3 -B scripts/submission_guard_power.py --deps "$D" --case reset-upload \
  --activity "guard-reset-vcd-$N" --tag "guard-reset-dc-$N"
python3 -B scripts/submission_guard_power.py --deps "$D" --case demo \
  --activity "guard-demo-vcd-$N" --tag "guard-demo-dc-$N"
python3 -B scripts/submission_guard_contacts.py --parent "guard-parent-$N" \
  --projection "guard-parent-power-$N" --solve "guard-reset-dc-$N" --tag "guard-contacts-$N"
python3 -B scripts/submission_guard_power.py --deps "$D" --case reset-upload \
  --activity "guard-reset-vcd-$N" --contacts "guard-contacts-$N" --tag "guard-reset-slot-dc-$N"
python3 -B scripts/submission_guard_power.py --deps "$D" --case demo \
  --activity "guard-demo-vcd-$N" --contacts "guard-contacts-$N" --tag "guard-demo-slot-dc-$N"
python3 -B scripts/submission_guard_current.py --tag "guard-current-$N" \
  "guard-reset-dc-$N" "guard-demo-dc-$N" "guard-reset-slot-dc-$N" "guard-demo-slot-dc-$N"
"$D/venv/bin/python" -B scripts/submission_guard_geometry.py \
  --tag "guard-rail-geometry-$N" --current "guard-current-$N"
python3 -B scripts/submission_guard_feeds.py --tag "guard-feeds-$N" --current "guard-current-$N"
```

The [simulator runner](../../scripts/submission_guard_spice.py) lists
the eight package names, upstream URLs and SHA-256 values. The retained
local inputs are under `$B/guard-spice-tools-01`. Ubuntu package hashes
were checked against its package index. The OpenVAF hash pins the received
distribution. The runner expects the recorded Linux amd64 image locally.
It downloads nothing. The isolated build uses one CPU, a 2 GiB limit and
no network. The second build reproduced both PSP model binaries.

```sh
python3 -B scripts/submission_guard_spice.py --deps "$D" \
  --packages guard-spice-tools-01 --tag "guard-spice-runtime-$N"
python3 -B scripts/submission_guard_reset.py --deps "$D" \
  --runtime "guard-spice-runtime-$N" --tag "guard-reset-pins-$N"
python3 -B scripts/submission_guard_review.py --deps "$D" --tag "guard-release-$N" \
  --geometry "guard-rail-geometry-$N" --feeds "guard-feeds-$N" \
  --reset "guard-reset-pins-$N" --selector "guard-selector-$N"
python3 -B scripts/submission_guard_review.py --deps "$D" --tag "guard-release-$N" --verify
```

## Local receipts and custody

The reviewed `build/lean-timing/guard-release-01/report.json` records
the exact source hashes. The electrical and selector runs use suffix
`01` except for `guard-spice-runtime-02` and `guard-reset-pins-02`.
The stable JSON content digest is
`53373cb71b70f40e73dca756683470674b1b8a2b205ec813d8453f38a56053fb`.
It excludes run paths and times. The actual `guard-evidence.json` file
digest is `b592eacb42aca87ee325624b9705adf929654de39955206393e53a3407335c32`.
`host-limits.tsv` has digest
`6af7a791a9efc6c2533aa36ef0d820687959514b70e393afd9a8150b959ff15a`.
A clean-commit rehearsal writes its own decision to
`build/submission/<attempt>/review.md` only after final readback.
Use its matching `report.json` and source commit as the authority.

Protect the original fallback, the guarded route, export, schematic,
raw timing and electrical sources, successful attempts, release ZIPs,
failure logs and clean-commit readbacks. They are outside Git. Copies
within this checkout are not independent recovery. Keep the shared
dependencies and CAD lease. The preliminary one-cell probe, first
simulator build (missing linker dependency before retry), first reset
run, unpacked scratch parent copies and fresh-source test directories
are working material for later review. Do not retire evidence or
scratch work without approval. The [partial recovery](#replaying-with-archived-inputs)
tested the archived inputs on this machine. It establishes neither an
independent second backup of the full evidence nor an off-machine replay.
