# Pinwheel website

The [essay](https://attilio-castano.github.io/pinwheel/) asks what a machine
can know by the time it has to act. The [four experiments](https://attilio-castano.github.io/pinwheel/experiments/)
let you change the design and see who can tell the difference.
[Technical evidence](https://attilio-castano.github.io/pinwheel/evidence/)
links each result to its assumptions, sources and limits.

Run `python3 -B scripts/build-explorer.py` from the repository root with Python
3.12 or later and the full Git history. Open `build/explorer-site/index.html`.
To share the offline version, keep all seven files together under these paths.

| Page | Path under `build/explorer-site/` |
| --- | --- |
| [Essay](essay.template.html) | `index.html` |
| [Experiments](experiments.template.html) | `experiments/index.html` |
| [Observation](observation.template.html) | `experiments/observation/index.html` |
| [Equivalence](extra-clock.template.html) | `experiments/extra-clock/index.html` |
| [Architecture](architecture.template.html) | `experiments/architecture/index.html` |
| [Composition](composition.template.html) | `experiments/composition/index.html` |
| [Technical evidence](evidence.template.html) | `evidence/index.html` |

Each file embeds its own figures, styles, data and controls. Links to source
files and reports open GitHub. The pages share [navigation](page.template.html),
[typography](site.css) and [plot helpers](site.js). The [renderer](../../scripts/explorer_site.py)
checks local links, README destinations and cited line ranges and headings
in the checkout or the recording’s Git revision. For the full **Program to pins**
session, see the [earlier design explorer](#earlier-design-explorer).

## Figures and evidence

The essay includes two thought experiments between figures 2 and 3.

- **Clock 12 (`#descriptions`).** Feed the original UART waveform to the
  [two-register sampler](../../Pinwheel/Hardware/InputLatency.lean#L23-L30)
  using an ideal wire and a shared clock. This combines results from
  distinct digital models. A physical link also has to meet the capture
  assumptions.
- **Two histories (`#two-wires`).** Inspect ticks 2, 3 and 4. The line
  that rises follows the revised controller’s recording. The alternative
  is a hypothetical line held low. Both produce two low samples before
  the program can distinguish them. The old controller stops at tick 2.

The [I²C revision table](https://attilio-castano.github.io/pinwheel/evidence/#write)
compares `95da15ef` and `a256e784`. The renderer checks the cited lines
in both Git revisions and compares the bytes of `Pinwheel/Compile/I2CProofs.lean`.
The controller, instruction at address 77 and proof for that step changed.
The unchanged file imports that step through the phase proofs.

### Numbered figures

1. **Routing.** Magnify the signal and clock routes on the frozen 8×4 streaming
   design. This plot shows route centerlines with colors by metal layer and a
   separate clock overlay. Line widths are exaggerated. Power grids, vias, metal
   patches and cell internals are omitted.
2. **UART (`#uart`).** Change the byte, set the duration and inspect a clock.
   The [interactive figure](essay.js) computes the start bit, eight data bits
   in wire order and stop bit using the [frame definition](../../Pinwheel/UART/Spec.lean#L18-L25).
   The cursor selects the symbol at the clock divided by the duration, rounded
   down. The initial settings match the [recording](uart-trace.json) and
   [static waveform](uart.svg) used in the README and the script-free page.
   The [theorem](../../Pinwheel/Compile/UART.lean#L75-L77) is about the compiled
   program in Lean. The browser illustrates its specification.
3. **Input delay (`#latency`).** Follow the same low sample at clock 0 into
   register 1 at clock 1 and register 2 at clock 2. UART and SPI illustrate
   [the timing models](../input-latency.md). The SPI example allows two ticks
   for a one-tick reply plus two ticks of input delay. The I²C example uses
   the data line from the revised write in the observation experiment. The
   plot shows clocks −4 through 5, with the release at clock 2.
4. **One reset, four programs (`#composition`).** The segment lengths come
   from successive end times in the [four-program replay](../research/streaming-8x4-jane-street-behavior-20261115.md#four-programs-on-one-instance).
   The 22,323 edges include host activity. This run compares the generated
   design with the gate implementation. The composition experiment below
   compares two queue implementations on a different, two-program run.
5. **Samplers (`#one-clock`).** Toggle the location on the full design. The
   detail covers x = 706–856 µm and y = 452–522 µm, with the two
   [sampler registers and input nets](../research/streaming-8x4-raw-input-capture-20261203.md#routed-path)
   highlighted.
6. **Deadline (`#deadline`).** Choose 27, 28 and 29. The builder illustrates
   the [4 MHz trials](../research/streaming-8x4-timing-envelope-20261203.md#uart-and-i²c)
   with three cases in `deadline_cases()`. The first two reads captured all
   585 bits including overhead. The third retained 11 bits. See the
   [theorems](../../Pinwheel/Hardware/StreamingReady/I2CReadSession.lean#L201-L229)
   and [test driver](../../scripts/streaming_8x4_timing_boundaries.py#L213-L260).

To regenerate figures 1 and 5 only, use Node with `sharp` and the archived
[November 7 DEF](../research/streaming-8x4-hold-cap-trial-20261107.md#reproduction-and-custody).
The renderer verifies the full SHA-256 before plotting. Routine builds use the
committed WebP plots and require neither Node nor the archived layout.

```sh
node scripts/render-pinwheel-layout.cjs /path/to/trial.def
```

## Observation

- **Input registers (`#latency`).** Start at two registers and remove one.
  The [figure](observation.js) shifts illustrative UART and SPI signals and
  the recorded I²C data line. It shows one decision for each protocol. Only
  UART moves its decision with the observed start. With one register SPI
  recovers and the original I²C rule still fails.
- **SPI timing (`#budget`).** The two registers stay in place. The marker
  compares the half period with the device delay plus two ticks, following
  the [mode-0 bound](../../Pinwheel/SPI/Latency.lean#L87-L97).
- **SPI transfers (`#session`).** Compare three recorded transfers on
  the earlier buffered digital SRAM model. The builder extracts post-edge clock
  and data commands and raw reply inputs from [the checked session](buffered-session.json).
  Each plot starts at START and stops before the completion frame. All three
  have the same 260-clock time axis. The [later proof](../protocols/buffered-spi-refinement.md)
  concerns a single admitted transfer under its stated assumptions.
- **STOP echo (`#stop`).** [The exporter](../../scripts/ExplorerStop.lean)
  runs two reference controllers in Lean with two-clock input latency,
  two-clock phases and a 16-clock wait budget. A target acknowledges address
  0x53 and data 0xA6. The controllers observe the same bus through the first
  check. The old one faults. The revised one waits for two high observations.
  See the [latency study](../input-latency.md).
- **Two repairs (`#policy`).** Flip any of the five samples. The editor
  evaluates each history up to each rule’s first verdict. It compares the two
  [proposed rules](../input-latency.md#the-revision) on short sequences
  with a two-tick quiet interval. Select **Alternating** to see five samples
  of a sequence that can keep the revised check waiting. Each low
  [restarts the count](../../Pinwheel/I2C/Controller.lean#L53-L57) and each
  high [restores the waiting budget](../../Pinwheel/I2C/Controller.lean#L89-L93).
  The [completion theorem](../../Pinwheel/I2C/Latency.lean#L147-L155)
  requires a quiet interval. Only the revised rule and the original
  controller in figure 3 have recorded runs.

## Equivalence

- **A device that counts (`#peer`).** The original and B hold the clock low
  for eight and nine ticks. The figure uses those durations from the
  recordings below. The reply is a thought experiment. A device answers
  zero when the duration reaches a selected threshold, one otherwise.
  Replay copies the original answer to B. Independent responses diverge at
  threshold nine. This device lies outside the family in the Lean proof.

- **Choose a test (`#comparison`).** All three recordings have the same
  decoded byte. Only the original and B also meet the timing bounds. Neither
  replacement matches both wire levels at every tick. The builder compares
  the SCL and SDA traces from tick zero to find the first differences at
  ticks 121 and 129. With scripting disabled the table shows the timing test.
- **First acknowledgment (`#ack`).** The upper plot follows the whole read from
  START through termination. The lower plot magnifies 18 core clocks, starting
  two clocks before the first ACK rise. The capture reads SDA immediately
  before SCL falls. The shaded window marks the permitted capture edges.
  Inserting a register repeats one interval, shown hatched in the two delayed
  versions. All three return 0x96. The nominal direct RTL uses 503 clocks.
  Delaying the high phase pushes the sample from 5 to 6, outside the directed
  window. Delaying the low phase stretches it from 8 to 9 with the sample still
  at 5. The [bounded proof](../../Pinwheel/Hardware/Reactive/I2CReadTarget.lean#L139-L160)
  covers the original and low-phase versions, starting with the program installed.
- **Two queues (`#queue`).** The [illustration](extra-clock.js) follows three
  words through two slots as a pointer moves or the words shift. The
  [public-pin theorem](../../test/StreamingReadyTxShiftProof.lean#L49-L71)
  applies after initialization to every finite public input history. The
  [deadline proofs](../../test/StreamingReadyTxShiftProof.lean#L263-L303)
  reuse the original I²C results for the replacement queue.

## Architecture

- **Capacity (`#capacity`).** The builder runs the [prototype compiler](../../scripts/compact_execution.py#L91-L123)
  on linear sequences of 31 and 32 holds. It checks that the first fills all
  32 rows and that the second fails because it requires 33. Selecting
  **Separate register** subtracts one row for these linear programs. The
  [actual revision](../storage/compact-execution-study.md#full-capacity-follow-up)
  also increased the size of the memory.
- **Paired successors (`#branch`).** Open the explanation of a single read
  to see the branch illustration. The waiting machine holds its previous
  output during a one-clock read. The paired machine reads both candidates
  during the pulse.
- **Placement (`#area`).** Counts, area and slow-corner setup margin come from
  [matched post-clock-tree measurements](../../physical/experiments/physical-target-results.json).
  The [SRAM dimensions](../storage/compact-execution-study.md#full-capacity-follow-up)
  describe the earlier control and revised design. The 26.46% reduction applies
  to placed instances in that comparison. The die allocation stayed the same.

## Composition

- **Release (`#release`).** Vary the last nine samples and the transfer
  named by the host independently. The [release rule](../../Pinwheel/Program/StreamingReadyExecution.lean#L157-L164)
  is illustrated for a completed read with an empty transmit path and a
  matching generation. The [session proof](../../Pinwheel/Hardware/StreamingReady/SessionProof.lean#L74-L115)
  establishes what the next program inherits.

- **Program switch (`#handoff`).** The builder uses the [streaming compiler](../../scripts/streaming_ready_compile.py#L242-L281)
  to obtain the seven I²C and four SPI instruction words. The [five steps](composition.js)
  summarize key states in a [13,987-edge simulation](../protocols/streaming-ready.md#warm-i²c-to-spi-switch).
  The diagram draws the actual words and skips the intervening clock edges.
  The [replay driver](../../scripts/ready_tx_fifo_replay.py#L116-L186) checks
  both queue implementations, including a stale start after the upload.

## Reproducing the clock recordings

A normal website build uses [clock-traces.json](clock-traces.json). To regenerate
it, install the [pinned Lean and CAD tools](../development.md), use a fresh tag
and run the following from the repository root. Build the library first on a
fresh checkout. The replay allows 30 minutes for its own library check, and a
first build can take longer.

```sh
lake build
python3 -B scripts/check-i2c-fetch-retiming.py --tag extra-clock
python3 -B scripts/explorer_clocks.py build/i2c-fetch-retiming/extra-clock
```

The replay lowers and simulates the three circuits, checks the targets
and timing witnesses and writes a report with the full traces. The collector
checks the report and trace hashes, reruns the separate STOP scenario in Lean
and writes `build/explorer/clock-traces.json`. Compare the `reads`, `window` and
`stop` fields to the retained file. A different checkout can change the source
revision recorded next to those observations. After reviewing a new candidate,
use `--refresh-receipts` as described below. The collector checks the hardware
source revision separately from the hash of the STOP exporter.

## Earlier design explorer

For comparison, run `python3 -B scripts/build-explorer.py --reference` and open
`build/explorer-reference/index.html`. This separate local build includes the
earlier architecture views, protocol recordings and evidence browser. Its
recording source dialogs show the verified historical Git tree. Editorial
source dialogs show the current checkout. The following walkthrough describes
this reference build.

## Use it during design

Start with **Start here** for the project story and visible behavior. To inspect a
design question against an exact implementation, open the component or transition
that owns the question, follow its source and evidence, and make the unresolved
obligation explicit.
For example, changing program storage requires checking both uploaded capacity
and whether the next instruction is available on its required edge.

The **Program to pins** view follows a bounded buffered SRAM SPI session through
source, concrete image, accepted loading, execution and retained ownership.
Each connection states whether it is a kernel theorem, a finite executable
comparison or an open obligation. Read that boundary before generalizing a
recording to another program or implementation.

The execution-link panel compares parametric SPI and the fixed four-byte
reactive I²C source. Both have kernel source/decoded-image interpreter proofs
for arbitrary execution prefixes and inputs. A [later SPI proof](../protocols/buffered-spi-refinement.md)
connects the supported source to packed circuit state and the initialized digital
SRAM model for one admitted transfer. The buffered I²C connection remains open.
Selecting I²C changes the displayed proof scope while the recording follows SPI.
[The source-execution study](../protocols/buffered-source-execution.md) owns the
exact theorem boundaries and focused reproduction gate.

The session executes three transfers across 691 actual digital SRAM-model
edges: four-byte SPI, another payload using the same image, then a one-byte
replacement with a slower clock. Source and independently resolved peer
execution, typed SRAM/public state and the full-register reference are compared
by the exporter. The [SPI bridge study](../protocols/buffered-spi-source.md)
owns the kernel premises, finite evidence and next obligations. Frames are
post-edge except command rejection, which records admission before the edge.

When a design changes, refresh the recordings and their source snapshots,
inspect successful and rejected transitions, and update the associated design
question. A clear graph is a navigation aid; the linked checks establish what
the design actually supports.

## Protocol recordings

The walkthroughs play frozen Lean model executions. The browser displays recorded
states; it does not simulate a protocol. Each recording identifies its source
bytes, input convention and evidence scope. These are digital model observations,
not paired RTL, silicon, serial transport or physical timing measurements.

### UART

The first walkthrough uses byte `0x53` and four intervals per symbol. Its frozen
data comes from `Compile.UART.program` and `Compile.UART.execute` in the original
32-slot timed Engine reference. All 42 states are checked against the independent
UART waveform and transmitter busy state, plus exact completion and boundary
checks. The recorded PC/countdown belong to that model. The paired path embeds
and widens this program; the recording describes the original reference engine.

There are ten four-interval actions followed by HALT. Cycle zero is the interval
immediately after action entry; cycles 0–39 are busy and 40–41 are completed.
When stopped, PC and remaining counter are absent. The HALT row is highlighted
to explain completion, not to claim that stopped state has PC 10.

### SPI

Four recordings transmit `0xa6` and receive `0x96`, one for each CPOL/CPHA mode,
with four cycles per half-period. The compiled Reactive program is checked at
every cycle against the independent SPI transaction reference, waveform and
capture contracts. Displayed MISO is the input consumed on that cycle's edge;
package input latency and electrical timing are outside this fixture.

The eight samples occupy capture slots 0–7 in wire order. Their packed register
value is `0x69`; decoding the MSB-first transfer gives `0x96`. An untouched slot
shows a dot, while an observed zero shows `0`.

### I²C

Four environments execute the same canonical 115-row one-byte write image:
normal acknowledgments, three-cycle clock stretching after each SCL release,
address NACK, and SCL held low until bus qualification times out. The exporter
checks every image record and execution edge against the independent I²C
reference using an edge-driven resolved-wire peer.

The displayed bus is resolved from the controller and target's pull-low commands
and is consumed on the next engine edge. Capture markers identify the preceding
edge's observation. Slots 0 and 1 hold address and payload ACK flags: zero means
ACK, one means NACK. The NACK path completes STOP while skipping the payload;
engine completion and protocol success are separate. The stuck-clock path times
out before START, releases the controller drivers and has no completed result.

The wait budget displays the number of blocked observations remaining, including
the last allowed one. Use event jumps to find ACK captures, branches and STOP,
or the 48-interval window to inspect a short part of a transfer. The program pane
follows the current PC; its full view also shows rows skipped by the selected case.

## Validate or rebuild the retained snapshot

The committed UART, SPI, [I²C](i2c-traces.json), [buffered SPI](buffered-session.json)
and [clock](clock-traces.json) JSON files contain the retained recordings.
[recordings.json](recordings.json) stores their source and semantic-hash receipts.
The builder verifies the ten earlier runs and the new clock recordings for both builds.

With the full Git history, Python can validate the retained recordings and
rebuild the site without running Lean.

```sh
python3 -B scripts/build-explorer.py --check
python3 -B scripts/test-explorer-recordings.py
python3 -B scripts/build-explorer.py
```

For a browser check, make Playwright and its Chromium browser available to
Node, then run `node scripts/test-explorer-pages.cjs`. Set
`CHROMIUM_EXECUTABLE_PATH` to use a separate local Chromium installation.
The test loads the built files offline at seven widths from 320 to 1360 pixels,
checks the markers against the traces and exercises the controls and links.
It also follows the essay, four experiments, evidence and index with scripts disabled.

Routine builds read the committed JSON files and check all recording digests,
source hashes and session structure. Source hashes and
recording excerpts resolve against the recording's verified Git tree, so
checkout edits can publish with the same recordings. A normal rebuild refreshes
the presentation and editorial source excerpts. To demonstrate behavior at a
new revision, rerun the corresponding exporter and replay below.

## Publish with GitHub Pages

The [Pages workflow](../../.github/workflows/explorer-pages.yml) publishes the
site when changes reach `main`. It can also be dispatched manually on `main`.
GitHub Actions fetches history, validates the retained recordings and source
inputs, rebuilds the site and deploys the contents of `build/explorer-site/`.
Keep every verified source tree reachable in the fetched Git history. The
reference build stays outside the published directory.

Pages uses GitHub Actions as its publishing source. Recording refresh runs the
Lean models and comparisons. Publishing checks and displays that retained
evidence.

## Refresh from source

From the repository root, using the existing pinned Lean toolchain and committed
recording inputs:

```sh
lake build Pinwheel.Compile.UART Pinwheel.Compile.SPITransaction Pinwheel.Compile.I2CWriteTransactionProofs
lake env lean --run scripts/ExplorerTrace.lean docs/explorer/uart-trace.json
lake env lean --run scripts/ExplorerSPITrace.lean docs/explorer/spi-traces.json
mkdir -p build/explorer
lake env lean --run scripts/ExplorerI2CTrace.lean build/explorer/i2c-traces.json
lake build Pinwheel.Hardware.Buffered.SpiSource Pinwheel.Hardware.Buffered.SramModel
python3 -B scripts/ExplorerBufferedSession.py
python3 -B scripts/build-explorer.py --refresh-receipts
```

The buffered exporter writes `build/explorer/buffered-session.json`. After
the exporters have rerun their comparisons, `--refresh-receipts` validates
the I²C, buffered SPI and clock candidates present in `build/explorer/` and writes them
to `docs/explorer/` as compact JSON. It also updates `recordings.json`
and rebuilds the offline site. Routine builds and `--check` require matching
receipts for the retained JSON.

Each exporter records a generation revision and SHA-256 hashes of its input
files. The builder checks those hashes against the generation revision by
default. The `sourceTrees` bindings in `recordings.json` handle older traces
whose recorded bytes were first committed after their generation base. The
existing bindings resolve the ten earlier traces to `c46786f2`, which contains
the matching source bytes. The original generation revisions stay in the traces.

The buffered exporter compares the exact Python images to fresh typed Lean
constructor exports. When accepting a new buffered receipt, the builder checks
image bytes, decoded instructions and loops, and storage accounting against
the model from the committed source inputs. Routine builds verify the accepted
receipt and the retained transcript, observations, and session structure.

`content.json` contains curated component descriptions, claims and design
decisions. Review those descriptions and their line references when the design
changes; excerpt validation alone cannot establish that prose is still accurate.
`explorer.template.html` owns the earlier reference UI. GitHub collapses generated waveform JSON
in diffs. The template, descriptions, exporters and recording receipts are
visible for review.

After refresh, check the essay, all four experiments and the evidence links.
Try the two STOP rules, the three read schedules, the queue substitution,
the capacity limit and the stale command after reload. In the reference build, inspect
both targets, source dialogs, all four SPI modes, I²C
ACK/NACK/timeout outcomes, the buffered loading/reuse/replacement session,
event jumps and playback controls in a browser. Check
a narrow window as well. The explorer's
checks establish content and presentation consistency; hardware qualification
continues to use the repository's existing validation workflows.
