# Rehearsing the Jane Street entry

[Read the entry](jane-street-8x4-entry.md) · [Rules](competition.md) ·
[Physical evidence and open decisions](research/status.md)

The [competition candidate](competition.md#entry-status) is **guard-03**.
The [December 29 rehearsal](research/journal.md#2026-12-29--guard-03-rehearsal)
passed locally. To try the RTL below, use Python 3.12+ and Icarus Verilog.
The [full rehearsal](#guard-03) also needs the physical files and private
engineering inputs. See [release day](#release-day) for the hosted checks.

## Run the demo

To check the host interface, example programs, evidence readers and
negative controls with Python 3.12+ alone, run the following command.
It fails if a suite is missing, empty or skips tests. It runs in the
full local rehearsal and in the manual release verifier.

```sh
python3 -B scripts/check-submission.py --portable
```

To simulate the RTL, add Icarus Verilog to the path or use the
repository’s pinned `build/tools/` installation. An explicit
`PINWHEEL_TOOLS` directory takes priority.

```sh
python3 -B scripts/demo-entry.py --sensor
```

For a smaller [editable example](jane-street-8x4-entry.md#change-a-running-program)
run `python3 -B scripts/demo-entry.py --try-hx711 A64 --low-ticks 7`.
This loads a baseline and a changed image, measures the clock widths
and checks which input the peer selected. Use `A128`, `B32` or `A64`
and 1–256 ticks. These are digital simulation parameters. This mode
writes `experiment.json` separately from the fixed release regression.

The demo compiles the checked-in RTL, exercises four programs in
succession and runs a separate HX711 peer. It includes a conversion
that finishes while the host is idle. The peer records clock edges
and the host resumes the same transfer after a short polling timeout.
Open `gain.svg` in the printed directory to compare the observed clock
edges when a single instruction changes. The full rehearsal compares
this output to the [published figure](images/hx711-gain.svg).
The peer stays connected for a second read. The identical second
program returns different test values because the first pulse counts
selected different channels.
For a guard-03 functional gate comparison, add `--asset "$ASSET" --models
"$MODELS" --design guard-03`. Use the release ZIP and the directory
`$D/pdk/ihp-sg13cmos5l/libs.ref/sg13cmos5l_stdcell/verilog` from the
preparation below. No network access is needed for either demo.
To check the netlist extracted from the official `tt_submission` artifact,
replace `--asset "$ASSET"` with
`--netlist "$TT/tt_submission/tt_um_pinwheel_streaming_ready_d2.v"`
where `TT` is the directory containing its extracted files. Both options
check the exact released netlist and both model hashes before simulation.

**Simulator compatibility.** Ubuntu 24.04's Icarus 12 ran the RTL example
but left delayed IHP flip-flop inputs undriven in the functional gate
models. The first active clock then showed unknown values. Keep the
unknown-value checks and use a compatible simulator. The manual verifier
uses the [Linux x64 OSS CAD Suite](https://github.com/YosysHQ/oss-cad-suite-build/releases/tag/2026-09-13)
from the same release as the macOS tools. Check the archive against the
SHA-256 in the [workflow](../.github/workflows/ttihp27a.yml) and set
`PINWHEEL_TOOLS` to the directory containing `oss-cad-suite/`. The IHP
models are unmodified. Functional simulation assumes ideal gate timing.

## Guard-03

**Use `--design guard-03` for the hold-repaired candidate.** Omitting
`--design` selects the frozen November fallback. Each selection requires
one coherent set of three physical files. The RTL, license and TT metadata
are identical. See the [guard-03 measurements and receipts](research/streaming-8x4-guard-release-20261228.md)
for the decision and the remaining external inputs.

**Rehearse from the ZIP.** With the [prepared tools](#prepare-the-local-environment)
in `D`, use the local or released input ZIP as `ASSET`. Choose a fresh
directory `V` and attempt name `T`. Here `--tag` names a local run under
`build/submission/`. It creates no Git tag. The first command verifies
every member before restoring the GDS, LEF and logical Verilog.
Keep Git clean throughout.

```sh
V="$PWD/build/guard-views-01"
T=guard-entry-01
python3 -B scripts/submission_package.py restore-views "$V" --design guard-03 --asset "$ASSET"
python3 -B scripts/check-submission.py --resources "$D" --tag "$T" --design guard-03 --views "$V"
python3 -B scripts/check-submission.py --verify --tag "$T" --design guard-03
```

**Full local rehearsal.** On the development machine use the following
instead of the preceding rehearsal. It also checks transistor LVS, antenna,
gate-to-schematic connectivity, local timing, power, reset and the shuttle
model. The schematic and raw engineering files are private local inputs.
The ZIP alone cannot reproduce these extra checks. Use a fresh `T` and
the [engineering tag](research/streaming-8x4-guard-release-20261228.md#reproduce-the-engineering-checks)
matching the reviewed layout. Use the retained shared CAD lock.

```sh
D="$PWD/build/readiness/20261226/dependencies"
B="$PWD/build/lean-timing"
T=guard-entry-02
export DYLD_FALLBACK_LIBRARY_PATH=/opt/homebrew/lib
python3 -B scripts/check-submission.py --tag "$T" --design guard-03 --resources "$D" \
  --views "$B/guard-restored-01" --reference-cdl "$B/views-guard-03/complete-reference.cdl" \
  --guard-evidence guard-release-01
python3 -B scripts/check-submission.py --verify --tag "$T" --design guard-03
```

Open `build/submission/$T/review.md`. The runner replays the engineering
checks and compares the gate demo and sensor results to the separate
selector run. It copies `guard-evidence.json`, `guard-sources.json` and
`host-limits.tsv` into this attempt. Offline `--verify` reopens the
evidence at the same clean commit. It does not rerun the CAD tools.

**If some timing reports have been archived**, add
`--restored-timing "$RESTORE/build/lean-timing"` to the command with
`--guard-evidence`. Keep the recovered folders in a separate fresh
directory. The runner checks all 40 pinned report hashes before the long
jobs. It rejects missing, extra or overlapping folder names and never
substitutes for a present but incomplete local folder. See the
[minimum restored files](research/streaming-8x4-guard-release-20261228.md#replaying-with-archived-inputs).

**Check the host.** The limit table has one line per input and process
corner. Ask for the actual earliest and latest SDC-equivalent arrivals
at the macro relative to its clock, in signed integer femtoseconds.
Include data, reset, both polarities, variation and launch error. Keep the
header and replace **both** values in each of the 27 rows. The limits
themselves are not a measurement. Use Lean's [timing tools](validation.md)
to check the proposed row first and a provider file `ARRIVALS` when available.

```sh
python3 -B scripts/timing_contract.py --benchmark guard --require row --explain
python3 -B scripts/timing_arrivals.py --arrivals "$ARRIVALS" --require-pass
```

This assumes the same clock, slew, load and extraction models. For physical
release, repeat on the integrated layout under the accepted models. Sequence
power, selection and synchronous initialization as described in the
[bring-up notes](research/streaming-8x4-guard-release-20261228.md#reset-and-bring-up).
The [remaining competition steps](#release-day) are separate.

## Rehearse a clean commit

The examples here exercise the **frozen fallback**. Use [guard-03](#guard-03)
for the selected candidate. The archived `--trial` and `--layout-bundle`
options apply only to the November layout.

Use the [prepared dependencies](#prepare-the-local-environment) in `D`
and a fresh local attempt name. Keep the checkout clean until the command
finishes. The tag here names a directory under `build/`. No Git tag is created.

```sh
D="$PWD/build/submission-resources"
T=entry-01
python3 -B scripts/check-submission.py --tag "$T" --resources "$D"
python3 -B scripts/check-submission.py --tag "$T" --verify
```

To include the separate physical diagnostics, add `--trial "$TRIAL"` to
the first command. Use the restored `8x4-hold-cap-20261107/trial-02` in the
[verified evidence tree](research/local-evidence/recovery.md). This reads
the DC reports and replays the archived timing analysis. It also extracts
new parasitics with the current tools and repeats the analysis with the
original and stock constraints. Both sets of parasitics use draft rules.
Negative slack stays visible in the review. Inspect it separately from the
competition checks. A local competition pass cannot establish fabrication
readiness.

For the full local review, the original bundle also supplies the private
transistor schematic, often called the CDL. This needs the same retained
CAD image as the timing replay. Use a fresh `T` for each attempt.

```sh
python3 -B scripts/check-submission.py --tag "$T" --resources "$D" \
  --layout-bundle "$BUNDLE" --trial "$TRIAL"
python3 -B scripts/check-submission.py --tag "$T" --verify
```

The two options are independent. `--layout-bundle` checks the archive digest
and extracts only the complete schematic into the private attempt directory.
It runs the current IHP antenna and transistor LVS decks on the exact GDS,
then compares the logical netlist used in the proof against each instance
and pin of that schematic. None of these private inputs goes in the ZIP.
The release ZIP is sufficient as the physical input to the competition checks.

The runner performs the following checks in order.

1. Verify the release inputs, tools, PDK, workflows and Git revision.
   Run the public tests.
2. Build the Lean foundation and separate Witness library. Audit the
   declarations and run the executable suites and axiom rejection control.
3. Generate the chip manifest. The known Ethernet SNI experiment requires
   60 MHz, above the design target, and stays outside the entry demo.
   Fail on a mismatch or an unfamiliar warning.
4. Regenerate the four RTL files. Check all four against their SHA-256 pins,
   compile the top and run twelve bring-up cases over the three I²C settings.
5. Compare the RTL directly to the released logical netlist. Pair all
   6,039 register bits, check clocks and resets, and compare next state
   and outputs with ABC. Prove the initialization edge in each model
   with Yosys. Require four comparator controls and two wrong reset
   expectations to fail in the intended way.
6. Replay the exact logical gate netlist, the sampler mutation, RTL traces,
   the four-program session and 41 host, serial, UART and I²C boundary cases.
7. Stage the reviewed GDS, LEF, netlist and metadata. Run the ten checks
   selected by the pinned Tiny Tapeout checker. Inspect the native journal,
   test XML, rule categories and markers. Convert GDS to OASIS and compare
   geometry and labels, then reopen both ZIPs.
8. Run the peer demo using the netlist inside the ZIP. With the private
   inputs, compare the transistor schematic, read the DC reports, rerun
   timing and trace the short reply, request and CRC paths.
9. Recheck the clean commit and the saved evidence, including any
   selected diagnostics, before writing `local-pass`.

The runner never publishes or contacts the organizers. It preserves each
attempt on failure. Inspect `build/submission/$T/report.json` for the
current phase and hashes, and the corresponding logs for details. Source
gates also keep their logs in `build/{validation,witness,release-rtl}/$T/`.
The fast `--verify` path reopens a complete attempt in place using the
same clean commit, Python and Git. It checks stored outputs without rerunning
the solvers. It does not authenticate a report received from someone else.

| Output under `build/submission/$T/` | Purpose |
| --- | --- |
| `review.md` | Start here for the release hash, checked scope, sensor plot, diagnostic limits and links to the raw evidence. |
| `package/pinwheel-ttihp27a.zip` | Only this release asset is consumed by the manual workflow. |
| `package/tt_submission-local-preview.zip` | Local geometry and packaging exercise. Its commit, repository and run fields are empty. |
| `precheck/precheck-run/tt/precheck/reports/` | Raw local check results and three native deck reports. |
| `equivalence/` | Register mapping, combinational networks, ABC verdicts, reset proofs and six negative controls. |
| `behavior/` and `demo/` | Public-pin simulation receipts and traces. |
| `layout/readback.json` and `reference.cdl` | Optional transistor and antenna results and their exact schematic. `report.json` also records the independent Verilog comparison. |
| `timing/readback.json` and `power/readback.json` | Optional timing replay and DC readback for the exact GDS. |
| `current/readback.json` and `current/timing/readback.json` | Fresh parasitics and current-tool results paired with the archived parasitics. |
| `reply/report.json` and `shift/readback.json` | Mux control proof, observed data directions, hold margins and electrical checks. |

With diagnostics enabled, `--verify` reopens the plans and parasitic files,
hashes all 72 archived-tool and 36 current-tool corner logs and checks
the timing and DC extrema against the individual results. It checks the
reply guard proof log and its four controls and reconstructs the data
directions and electrical limits from the 18 additional shift logs.
It compares the displayed review against the saved evidence.

## Prepare the local environment

The full native path is tested on Apple Silicon. Install the
[pinned Lean and hardware tools](development.md#toolchain), Python 3.12+,
Git, curl, uv, Cairo for the stock template and Docker with arm64 and
amd64 support. The archive pins are in
[hardware-toolchain.json](../tools/hardware-toolchain.json). Keep the
downloaded archives with the installed tools. The PDK and heavy results
are ignored local dependencies. Use a separate checkout if other work is
active and share one CAD lock across checkouts.

Use the preserved `pinwheel-8x4-hold-cap-rehearsal.tar.gz` from the
[recovery record](research/local-evidence/recovery.md) as `BUNDLE`.
Alternatively use `--asset "$ASSET"` in place of `--bundle "$BUNDLE"`
with a frozen ZIP, or `--asset "$ASSET" --design guard-03` with the
candidate ZIP. Only the three physical files are
recovered. The rest of the candidate comes from the current checkout.

```sh
D="$PWD/build/submission-resources"
TOOLS="$PWD/build/tools"
mkdir -p "$PWD/build/streaming-tt-resources"
LEASE="$PWD/build/streaming-tt-resources/heavy.lock"
test -e "$LEASE" || touch "$LEASE"
python3 -B scripts/prepare-submission.py --out "$D" --tools "$TOOLS" \
  --lease "$LEASE" --bundle "$BUNDLE"
```

For a worktree with shared tools, supply the existing absolute paths instead.
Use a fresh directory without spaces. Preparation fetches pinned public Git
objects, the official KLayout converter package, actionlint, Python 3.11
environments and the Ciel CMOS5L PDK. It reads the stock SDC directly from
the pinned LibreLane image. The local checker uses the upstream Python
source, the PDK rule files and bounded Docker runs for KLayout. The hosted
action has its own Ubuntu and Nix runtime.

### KLayout images

Check for the two local image names before building. Keep working images
in place. On a new host, build only the missing images. The first recipe
uses [the official Nix KLayout pin](https://github.com/TinyTapeout/tt-support-tools/blob/18d837117bb87eb958fb0bd8702b498aed1652f7/precheck/default.nix).
The second uses the 0.30.12 amd64 package specified by
[custom_gds](https://github.com/TinyTapeout/tt-gds-action/blob/cb8b42247b1281559588339aa31dc0229e10a273/custom_gds/action.yml).
Use an empty context or a directory containing only that package.

```sh
P=pinwheel-ttihp27a-precheck-local:0.30.8
C=pinwheel-ttihp27a-converter-local:0.30.12
docker image inspect "$P" "$C" --format '{{.Id}}'
```

```sh
docker build --platform linux/arm64 -t "$P" - < tools/submission/precheck.Dockerfile
mkdir "$D/converter-input"
cp "$D/klayout_0.30.12-1_ubuntu24.04_amd64.deb" "$D/converter-input/"
docker build --platform linux/amd64 -t "$C" \
  -f tools/submission/converter.Dockerfile "$D/converter-input"
```

For the optional archived timing audit, also retain the arm64 base image
from the first recipe. Its exact image and OpenSTA executable are checked.
A rebuilt image with different bytes needs a separate review.

### Check placement on the December 27a project list

This optional experiment uses the [December 25 snapshot](https://github.com/TinyTapeout/tinytapeout-ihp-27a/tree/3c66f7c4593b62ca7990b1f4016b801352a6e5d4).
It tests whether the published tools can ingest the preview, place the
8×4 macro and select the right gates. It cannot reserve a slot. The
submission and release workflows do not depend on this experiment.

Use the prepared release tools in `D` and the preview from the local
rehearsal named `T`. The first command fetches three public repositories
and their Python dependencies. Use a new `S` for a fresh installation.
The second command runs offline. Set the Cairo library path to the
installation used by the Tiny Tapeout tools.

```sh
S="$PWD/build/parent-resources"
python3 -B scripts/prepare-submission.py --parent-only --out "$S"
DYLD_FALLBACK_LIBRARY_PATH=/opt/homebrew/lib "$S/parent-venv/bin/python" -B \
  scripts/submission_parent.py --snapshot "$S" --resources "$D" \
  --preview "build/submission/$T/package/tt_submission-local-preview.zip" \
  --out build/parent-check-01
```

The runner compares GDS with the OASIS round trip, then runs the
upstream configuration with and without one local project. The fixture
has an invalid example URL and an all-zero commit. A second placement
holds every original macro fixed. For the default placement, Yosys checks
each packed signal and the switch enable. Icarus runs all four example
programs through the generated user wrapper and released gate netlist.
This covers the selected wrapper in digital simulation. The full
selection tree, analog switches and board are outside the test.

Review `report.json` and `geometry.json` under the new output directory.
`scratch.json` identifies two isolated shuttle copies retained in the
temporary directory. Keep these with the logs until the review is done.
The [December study](research/streaming-8x4-submission-20261226.md#local-shuttle-configuration)
records what changed when the local project was added.

### Compare power connections to a built shuttle

[Run 98](https://github.com/TinyTapeout/tinytapeout-ihp-27a/actions/runs/51764353844)
contains the actual layout of the December 25 control. The optional
[reader](../scripts/submission_parent_power.py) compares the DEF, LEF and
filled OASIS against the locally configured control before making a
geometric projection for the fixed slot. It reads four public ZIPs by
digest. They total about 325 MB. GitHub lists expiry in March 2027.
Use retained, unchanged copies if these artifacts expire.

With GitHub CLI read access, fetch them once into a new directory.

```sh
A="$PWD/build/shuttle-98"
mkdir "$A" && (
  set -e
  cd "$A"
  base=/repos/TinyTapeout/tinytapeout-ihp-27a/actions/artifacts
  gh api "$base/17842811252/zip" > macros.zip
  gh api "$base/17842706256/zip" > foundry_submission.zip
  gh api "$base/17842562601/zip" > GDS.zip
  gh api "$base/17842117890/zip" > shuttle_index.zip
)
```

Then use the precheck Python environment and the local placement output.

```sh
"$D/venv/bin/python" -B scripts/submission_parent_power.py \
  --assets "$A" --check build/parent-check-01 --out build/parent-power-01
```

`report.json` separates observed contacts from projected ones. This
[diagnostic](research/streaming-8x4-submission-20261226.md#power-connections-in-the-december-shuttle)
reads existing files and leaves the parent and leaf layouts unchanged.

### Exercise the December controller and row multiplexers

The optional [selector test](../scripts/submission_selector.py) uses only
the `macros.zip` download above, the fixed placement and the two local
tool environments. It sweeps all 1,024 controller codes and then runs the
four uploads and the two-read sensor experiment at the local address.
Use a new output name for every run.

```sh
"$S/parent-venv/bin/python" -B scripts/submission_selector.py \
  --snapshot "$S" --resources "$D" --archive "$A/macros.zip" \
  --check build/parent-check-01 --out build/selector-01
```

Expect `original-select.log` to contain an intentional failure on the
empty slot. The second simulation uses [Tiny Tapeout’s tri-state
workaround](https://github.com/TinyTapeout/tinytapeout-ihp-27a/blob/3c66f7c4593b62ca7990b1f4016b801352a6e5d4/verilog/dv/mux/Makefile#L74-L81)
on a separate model copy. No Pinwheel instance uses those cells.
The reader checks that the original failure has the expected cause and
that the second test completes. See the [selector results](research/streaming-8x4-submission-20261226.md#address-selection)
for the scope of this mixed RTL and gate simulation.

### Check the extraction after a tool update

The combined rehearsal with `--trial` includes the second job below at
`build/submission/$T/current`. Both jobs use the restored trial’s frozen
DEF, its three draft RC rule files and the December Ciel LEFs.
The first keeps the archived OpenROAD version and requires identical
parasitics after removing the generation date. The second changes
OpenROAD and records any differences. It runs the current OpenSTA with
both sets of wiring under the provisional and stock constraints. Each
pair holds the timing tool, cell libraries and constraints fixed so the
comparison isolates the effect of extraction.

```sh
python3 -B scripts/submission_extract.py --trial "$TRIAL" --deps "$D" \
  --revision reference --out "build/extraction/$T-reference"
python3 -B scripts/submission_extract.py --trial "$TRIAL" --deps "$D" \
  --revision current --sta --out "build/extraction/$T-current"
```

Inspect `readback.json` for the full SPEF comparison and
`timing/readback.json` for the second run’s timing margins. The draft
rules and parent interface assumptions still need independent confirmation.

The combined rehearsal also runs the next two diagnostics with
`--trial`. To reproduce the analysis of the three largest hold deficits
separately, combine the current re-extraction above with the gate proof
in the rehearsal.

```sh
python3 -B scripts/submission_reply_hold.py --deps "$D" \
  --proof "build/submission/$T/equivalence" \
  --timing "build/extraction/$T-current/timing" --out "build/reply-hold/$T"
```

This checks the direct mux connections and proves two properties of
the reply controller after initialization. For 244 launch and capture
pairs, the input selecting that path stays blocked when the data changes,
assuming settled gates, clean register transitions and stable external
enables. Removing the state conditions breaks both proofs. This diagnostic
leaves every negative timing result in place. It supplies no timing
exceptions or guarantee about physical switching.

To see which transitions really occur during the four-upload demo,
replay the same public pin inputs with internal monitors. The probes
check both polarities of two selected shift paths under each set of
timing assumptions. They also request slew, capacitance and fanout
reports. A monitor observes functional transitions at settled clock
boundaries. It cannot measure delay.

```sh
python3 -B scripts/submission_shift_hold.py --deps "$D" \
  --corpus "build/submission/$T/behavior" \
  --timing "build/extraction/$T-current/timing" --out "build/shift-hold/$T"
```

For both hold diagnostics you can instead use the combined runner’s
`--timing "build/submission/$T/current/timing"`. See the
[observations and their limits](research/streaming-8x4-submission-20261226.md#shift-paths).

## Separate standard-flow build

The frozen design uses a routed and repaired layout. For an independent
comparison, start again with the exact regenerated RTL and the unmodified
8×4 Tiny Tapeout template. Run this separately from other heavy checks.
The first command stops after synthesis and exercises the new gate netlist.
The next checks that this smaller circuit preserves public behavior after
initialization. The final command attempts a complete route and records
elapsed time and status. Use fresh names. Time limits are local seconds.

```sh
RTL="build/release-rtl/$T"
python3 -B scripts/submission_stock.py --deps "$D" --rtl "$RTL" \
  --out "build/stock/$T-synthesis" --synthesis-only --corpus "build/submission/$T/behavior"
python3 -B scripts/submission_projection.py --deps "$D" \
  --build "build/stock/$T-synthesis" --out "build/stock/$T-proof"
python3 -B scripts/submission_stock.py --deps "$D" --rtl "$RTL" \
  --out "build/stock/$T-route" --timeout 23400
```

The stock synthesis has 5,799 registers. Its proof maps 5,794 bits to
matching RTL bits and encodes the three-bit frontend phase with five
one-hot bits. Of the remaining RTL bits, 33 may vary freely, 197 must
stay zero and 12 repeat other bits. ABC checks both initialization from
unrelated states and preservation of this relation on every subsequent
edge. Dropping the low transmit-shift invariant produces a counterexample
at the next bit. The proof checks the exact synthesized netlist.

The [December standard build](research/streaming-8x4-submission-20261226.md#stock-routing)
was still routing after six hours on four local CPUs. It reached the
6½-hour limit with 192 markers in its last complete pass and no final GDS.
The stock job cannot replace the frozen package. A different GDS would
need its own physical, digital, precheck and packaging evidence.
A local time measurement does not prove that a GitHub job timed out.

For a hosted measurement after approval, put the
[standard workflow](../.github/workflows/ttihp27a-stock.yml) on the default
branch and dispatch it on the reviewed ref. It accepts no release asset.
The job stages the original template configuration on a sparse checkout
and gives the official action up to six hours, including setup. Save the
run URL, commit, elapsed time and final log. A short failure or manual
cancellation does not establish a timeout. On success, compare the
`pinwheel-stock-build` hashes with the downloaded `tt_submission` and
review the separate precheck. The outputs belong to that new layout.
Neither workflow runs automatically on push or merge.

## Release day

Use [ttihp27a.yml](../.github/workflows/ttihp27a.yml) with the same
`design` selection used in the local rehearsal. The older `tt-rehearsal.yml` and November custom-GDS example
are preserved with the original research receipts.

The submission form accepts links to technical files. Once the exact
revision is public, use commit permalinks so the judges see the same
evidence even if the development branch moves.

| Topic | Link target in this repository |
| --- | --- |
| Architecture, verification and AI use | [Entry write-up](jane-street-8x4-entry.md) |
| Instruction set and assembler | [ISA](protocols/streaming-ready.md#instruction-representation) and [compiler](../scripts/streaming_ready_compile.py) |
| Loading and servicing a transfer | [Host interface](protocols/streaming-continuation.md#quad-host-wire-format) and [pinout](info.md) |
| New protocol example | [HX711 program and peer](../scripts/streaming_ready_hx711.py) and [measured clocks](images/hx711-gain.svg) |
| RTL, tests and reproduction | [SystemVerilog](../src/), [tests](../test/) and [demo](../scripts/demo-entry.py) |
| Guard-03 layout | [Release files, scripts, tools, changes and local results](research/streaming-8x4-guard-release-20261228.md#physical-build) |
| GDS and precheck | Use the successful hosted run for that public commit. A local preview has no run identity. |

1. **Check the flow and versions.** Use Tiny Tapeout’s `custom_gds` action
   for guard-03. [Jane Street’s FAQ](https://blog.janestreet.com/protocol-emulator-asic-competition/#faq)
   describes this option for designs large enough to reach the six-hour
   hosted limit. Document the [local timing of the standard build and the
   separate custom route](research/streaming-8x4-guard-release-20261228.md#physical-build).
   Recheck the latest
   [ttihp27a action](https://github.com/TinyTapeout/tt-gds-action/tree/ttihp27a)
   and support pins. Both manual workflows run the following read-only
   network check before building. It resolves the public action tag
   to a commit and stops if the rehearsed commit changed. Review upstream
   changes and rehearse any new pins before release.

   ```sh
   python3 -B scripts/submission_package.py check-action
   ```
2. **Choose the public commit.** Keep the [manual workflow](../.github/workflows/ttihp27a.yml)
   on the default branch for [manual dispatch](https://docs.github.com/en/actions/how-tos/manage-workflow-runs/manually-run-a-workflow).
   Select a reviewed commit and [rehearse it](#guard-03) before tagging it.
   The [offline verifier](../scripts/check-submission.py) compares the full
   commit SHA. If you choose a new merge, squash or documentation commit,
   use a fresh attempt even when the ZIP is unchanged. Record the commit
   and ZIP hash together. Later research can advance on `main` without
   moving the release tag.
3. **Publish with approval.** Use a simple tag such as `ttihp27a-v1`.
   Attach only `pinwheel-ttihp27a.zip` as the release input. Dispatch
   `ttihp27a.yml` on that tag **with the `guard-03` input** for this candidate.
   The default `frozen` input will reject it. The workflow keeps the rest of the research
   tree out of the official action’s documentation glob.
4. **Check the hosted evidence.** Require successful `gds`, `precheck`
   and `verify` jobs for the same commit and run. Confirm that
   `tt_submission`, `precheck_reports` and `pinwheel-verification` are
   downloadable. The last artifact binds the repository, commit, run URL,
   physical views, metadata, OASIS comparison and test reports. Check
   `portable-tests.log` for the public test results. The artifact’s
   `build/entry-demo/hosted/` folder also contains the RTL and gate pin
   traces, four-program replay and sensor comparison against the netlist
   from `tt_submission` itself.
   The run summary and `pinwheel-verification/pinwheel-links.md` give
   the commit-specific technical links for the form. Preserve the artifacts
   before GitHub’s retention expires.

   To check all of this in one step, use the same clean commit and local
   attempt `T` that produced the release ZIP. Set `RUN_ID` to the number
   at the end of the GitHub Actions run URL.

   ```sh
   python3 -B scripts/check-submission.py --tag "$T" --design guard-03 --verify --compare-run "$RUN_ID"
   ```

   Substitute `--design frozen` for a deliberately selected fallback.
   This option uses an authenticated [GitHub CLI](https://cli.github.com/manual/gh_run_view)
   with read access to `attilio-castano/pinwheel`. It checks that the repository
   and release are public and the tag resolves to the rehearsed commit.
   It downloads [the three artifacts](https://cli.github.com/manual/gh_run_download)
   and [the release ZIP](https://cli.github.com/manual/gh_release_download).
   It compares the uploaded ZIP, checks the reports against their native XML,
   matches the hosted geometry summary to the local comparison, and checks
   the raw traces, sensor results and form links. It relies on the hosted
   KLayout comparison for the downloaded OASIS. The new directory under
   `build/submission-downloads/` contains `comparison.json` only on success.
   Plain `--verify` stays offline. Neither command publishes or submits.

5. **File separately with approval.** Use the organizer’s form. Have the
   personal team details, public tag, write-up, run and artifact links
   ready. Review the required terms before consenting. Retain the receipt.
   Entering requires no purchase or separate shuttle order. If selected,
   submit separately to Tiny Tapeout by its March 2027 shuttle deadline.
   See the [deadline and brief](competition.md).

The competition decision and the [fabrication decision](research/status.md)
are independent. A green action cannot supply the missing extraction,
parent timing, power or allocation evidence.
