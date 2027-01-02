# Programming one Pinwheel or a network

## Proposed change

A wait gives a program a new origin in time. Put a pulse on one
device's output and a second can measure from that pulse. Wire several
open-drain outputs together and the first instant when **all** release the wire
can start the next instruction. **The time at which a test succeeds is
itself a value the next instruction can use.**

Try [Flow](../programmability/flow.md) in Python. A `Script` combines
`Hold`, `Wait` and one counted `Every`. Compile the same source to
ordinary upload words, inspect the calendar, run a trace or connect
several scripts. [The comparison](collective-interfaces.md) checks
old and new firmware byte for byte. [The review guide](collective-review.md#one-branch-one-review)
maps the small interface to the much larger body of mathematics.

| Edit | Consequence to check |
| --- | --- |
| [Speak](../programmability/flow.md#connect-a-second-program) | Change UART to I²C, SPI or JTAG on a powered chip. Let a second chip hear just the HX711 clock. Stretch the gap by two ticks. A fixed sample gives another valid mode. A wait recovers the intended one. |
| [Cooperate](collective-quiet.md) | Change one START bit. The vacancy moves from 2 to 4, the crew changes from 1 to 2 and yes becomes no. The 22-chip installation needs no additional requests during computation. |
| [Survive](collective-showcase.md#a-decision-in-two-words) | Give one voter a one-tick pulse. All honest voters still record the same decision. Delay the faulty contribution at just one listener and agreement can fail. |
| [Change the program on the same seven devices](collective-two-wires.md#reproduce-an-edited-address) | Swap two inputs on one chip. Every ballot still works. A table lookup can return a plausible bit even though its owner timed out. Inspect status too. |

To write a fourth program, [reserve two spare channels](../../examples/second_spare.py)
or [test the spread of three readings](../../examples/spread.py).
The latter needs one pulled-up net. Three local counts set pulse
positions. A fourth chip waits for the first low and samples once
at a fixed offset. Changing the offset changes the allowed spread.
A cold run costs 12 words, four host ports, 26 commands and 1,967
elapsed clocks through release. The [delay bound](collective-interfaces.md#one-wire-and-a-moving-origin)
has an indistinguishable pair at its boundary.

The cost includes concurrent host ports, launch, uploads and readout.
A host that already knows all three values can just subtract the
extremes. The point of doing it here is that local participants can
act without sending their inputs to a decision maker. See
[the prices](collective-review.md#what-does-the-interaction-save)
before transferring a result to a different configuration.

## Scope for a single review

Preserve the complete history of `codex/collective-protocols` against
`main`. [The results](results.md#what-can-a-reply-do-next) give the
principal mathematical claims. [The journal](journal.md) gives the
order of the experiments. The [programming laboratory](../programmability/README.md)
runs locally. The existing [site](../explorer/README.md) has its own
regression and [a separate integration decision](collective-showcase.md#where-the-laboratory-belongs).

* The competition chip, assembly format, release RTL and verified
  release procedure are unchanged. The single-device programs include
  a 10 Mbit/s SNI transmitter at five core clocks per bit. This requires
  a locked 50 MHz core, a suitable PHY and timely queue service. The
  [Ethernet study](ethernet-five.md) covers transmit only. There is
  no measured link, board qualification or 50 Mbit/s claim.
* The answer to the question in `6d0c2b3b:docs/pinwheel-fabrics.md`
  uses the challenge's ideal wires, simultaneous launch and common
  clock. It counts a retained one-miss timeout as a local no. A
  [stronger contract](collective-record.md#the-obstruction-on-readystep)
  requiring ordinary completion has a different answer. Two samples
  on one conductor do not give the two separate fault domains.
* The default Lean target stays unchanged. The foundation gate
  includes the research library. The [witness gate](../development.md#witness-library)
  checks the expensive examples separately. Check the [publication
  policy](collective-review.md#publication-guard) and [inventory
  tool](../../tools/pinwheel-evidence-pack/WHOLE_BUILD_RETENTION.md#inventory-a-set-of-runs-without-copying-them)
  independently of the mathematics.

The common ancestor is `37b4ef8f`. At the local `main` revision
`6d0c2b3b`, the only path edited on both sides is `docs/README.md`.
The insertions are at distinct locations. No merge was performed.
Start with the small existing-file diff, then follow the
[program, proofs and experiments](collective-review.md#one-branch-one-review).

```sh
git diff --stat --diff-filter=M main...HEAD
git diff main...HEAD -- lakefile.toml scripts/lean_libraries.py scripts/check-witness.py
git diff main...HEAD -- tools/artifact-policy.json scripts/check-artifacts.py
```

There are **17 modified files** and **2,319 additions**. Of the
additions, 1,742 live under `Pinwheel/Collective/`. These smaller
proof modules are grouped by [imports](../../PinwheelCollective.lean).
The change to the existing [inventory test](../../test/test_streaming_tt_replay_inventory.py)
is explained [separately](#a-failed-checkout-and-its-control).

One historical filename needs care. `50799632` reused the name of
an earlier study. `c6fa58bc` restored the [team study](collective-teams.md)
verbatim from `9df81fb4` and retained the new [crew study](collective-crews.md)
under its own name. Both original blobs were checked.

The [earlier policy](collective-review.md#first-audit) refused the full range.
At `d8520ade`, `range-01` checked the revised guard against local
`6d0c2b3b`. The full range passed. The check covered
4,403 versions at 2,337 paths in 843 commits, with 139,516,231
full bytes and 15,579,004 charged bytes. Eight ordinary paths. No
exemptions. One intermediate path, `Pinwheel.lean`, ends unchanged.
`cross-range-01` independently reconstructed the text revisions
and byte totals. The final local checks use `range-02` and
`cross-range-02` in `collective-clean-04`. They include the review
text itself. Rerun on the actual base and tip before integration.

```sh
python3.12 -B scripts/check-artifacts.py --base main --head HEAD
git diff --check main...HEAD
```

## Clean reproduction

The two clean sources used for the final review are

| Local clone | Commit | Checks |
| --- | --- | --- |
| `03` | `863db169704d7467f484e034c7e432fe07259e9c` | Clean proof build, portable gates and first tour |
| `04` | `d8520adefa8e9147d333a1d084a2a6bf9dd290bf` | Final executable changes, regressions and representative gate comparisons |

Both were made locally with `--no-local --single-branch --no-tags`
and verified with `git fsck`. They had 1,194 and 1,197 reachable
commits, respectively, no alternates and no inherited `build` or
`.lake` at checkout. Seven executable or test files changed between
them, all Python. We reuse results where inputs agree. Use the
[validation sequence](collective-review.md#clean-verification-boundary)
with fresh names. The log directory for each clone is
`build/validation/collective-clean-NN` in the research worktree.
Each logged command has separate input, output, UTC times and status.

In `03`, the first checks used Python 3.12.14, the pinned Lean 4.33.1 and an
existing pinned Icarus installation on arm64 macOS. The four portable
host suites ran first with fresh-checkout guards. All 115 tests ran.
The [tour](../programmability/README.md) with `--prove` checked the
RTL in 19.7 seconds and finished in 78.6 seconds including the
selected proofs. Times describe one run on this host.

* `fourth-01` exercised both spare-channel answers and a delayed
  installation. `guide-01` ran all five Python blocks of the Flow
  guide in order. The connected reader observed its first low at +4
  and sampled zero at +26. `spread-01` accepted the same readings
  with width one. `clock-01` saw the late A64 clock decoded as B32
  and the wait restore A64. All four include local kernel checks.
* `portable-submission-01`, `evidence-tests-01` and `historical-01`
  passed 105 + 29 + 10, 52 and 18 tests respectively. Counts from
  different gates can overlap. `sni-timing-01` reproduced 18 timing
  rows and checked the local GDS and nine saved partitions. No new
  extraction or timing signoff was performed.

### Clean proofs and reuse

In `03`, `foundation-01` built 2,744 modules and ran 8 kernel and 67
executable suites in 4,564 seconds. Its audit covered 131,109
declarations, including 81,540 theorems. The unapproved axiom
control failed as required. `witness-01` checked all 27 witness
modules. Its audit counted 66,621 declarations and 39,215 theorems
in an overlapping environment. It also rejected the unused private
axiom. The two counts must not be added.

| Report in clone `03` | SHA-256 |
| --- | --- |
| `build/validation/collective-clean-01/report.json` | `8cc67ac1d63d14c4b3b8e64de79c93325ef4a3c737d84735d924670cfea2b4ba` |
| `build/witness/collective-clean-01/report.json` | `1eb379a4ede71a67c94d1e320c43edb1ec2a4cc99b458cc32307f6c0db6600fa` |

An independent check, `collective-clean-04/modules-pilot-01`, loaded
both sets in `03`. The usual [audit](../../test/ProofAudit.lean)
selects names by prefix. We selected by **declaring module** too.
We matched the module names in `env.header.modules` against
Git's Lean files under the four library roots. We paired each module
with its entry in `env.header.moduleData` and ran `collectAxioms`
once per distinct name in `constNames`. The local
`ByModule.lean` and `owned.log` record the check.

* All 2,771 modules matched. Across the four libraries the check
  found 133,472 distinct declarations including 83,687 theorems.
  Transitive dependencies used only `propext`, `Classical.choice`
  and `Quot.sound` as axioms.
* 44 names lay outside the regular prefixes. These include six
  declarations in the earlier `ProcessorSystemFirmware` example
  and seven equality or congruence lemmas in the collective studies.
  All passed. This additional coverage describes this review.
  The standard release audit still uses its prefix filter.

In `04`, `reuse-01` matched all 3,045 recorded foundation input
hashes, the complete set of witness modules, the toolchain and
audit drivers. Only then did we reuse a local copy of the `03`
Lake outputs. There was one cold foundation and witness build for
these sources. The Python changes have their own checks below.

### A failed checkout and its control

The first clone, `195c68b3`, ran 4,269 Python tests in `python-01`.
There were 56 skips and one error. A fast writer could exceed the
limit and exit while the macOS poller was about to signal the process
group. `process-control-02` and `process-observations-03..05` preserve
the intermittent `PermissionError` and the successful repetitions.

`080f4f93` separates the [two fixture schedules](../../test/test_streaming_tt_replay_inventory.py).
One child flushes too much output and stays alive. The other has
already exited successfully. Both must be refused for the size
violation and report a closed group. `process-control-06` passed 24
repetitions and all ten tests in that module. The production runner
is unchanged. The original race can still interrupt a failing run
before it writes a final receipt. Treat such an interruption as
incomplete.

### Final programming checks

In `04`, `hardware-tools-01` stopped before installing anything
because the fresh checkout had no `build` parent. `hardware-tools-02`
created it and verified both pinned archives before installation.
`sram-inputs-01` checked five SRAM dependencies. `frozen-test-inputs-01`
staged the 22 historical inputs described [below](#what-can-already-be-recovered).
`candidate-inputs-01` and `restore-views-01` checked the existing
[rehearsal](journal.md#2026-12-29--guard-03-rehearsal) and recovered the
three immutable views from the ZIP. The gate checks use that private
local netlist and separate copies of the two pinned model sources.

In the same clone, `python-01` passed **4,276** tests, 745 from
the collective suites. There were 43 skips and no failures. Two
tests use Linux process observations unavailable on macOS. Of the
41 opt-in historical tests, 18 clean-source controls ran separately
in `03`. The other 23 historical fixtures were outside this pass.
The [compatibility checks](collective-interfaces.md) in `firmware-01`
passed both fixed digests from `080f4f93`. They cover 4,139 image
instances and 18 complete installations containing 914 images. The
latter include schedules and wiring. This tests finite corpora.

* `tour-01` ran all three acts in RTL and checked the selected Lean
  claims. It took 19.3 seconds for pins and receipts, 22.5 seconds
  including proofs with the local cache. `guide-01` ran all six
  Python blocks in the revised [guide](../programmability/flow.md).
  One chip received UART `0x96` and switched to SPI without reset. The
  6,608-edge trace includes a 235-clock queue stall.
* `session-controls-01` rejected a wrong upload, a missing write
  and an extra script. A local variable in the inspection script
  hid the directory name after those checks. The corrected
  `session-controls-02` reproduced all three rejections with the
  same raw pins. None received a checked calendar.
* `flow-01` compared 12 connected sessions over 62,983 chip clocks.
  The kernel checked the installed programs, passive contacts,
  execution, polls, samples and queued results. Trace SHA-256
  `da7f5a72b2284f56b0ce5d8917ef8d258d6aa6a7f552fef799840a9841862846`.
* `board-01` replayed address `001000`. At 28 clocks per pair it
  read address 9. At 29 it read the intended address 8. With the
  inputs swapped on port 5 both reads yielded 1 and both statuses
  reported FAULT. All four ballots were unchanged. The two
  separate lookups and ballot decisions have kernel checks. The
  warm reloads and lost-trigger control here are RTL observations.
  For the earlier gate run see [the shared board](collective-two-wires.md#decision).
* `short-01` compared the independent banks with a short in RTL.
  The stimuli were identical for each wiring. In both trials all
  six honest voters recorded no with separate wires and yes with
  the short. One trial started with unanimous honest no. The
  other was a split proposal. Only the first violates validity.

### Representative functional gates

Use [the focused comparison](collective-review.md#reproduce-the-representative-gate-pass)
with the same guard-03 inputs. These are checks of logical behavior
on the selected inputs. Chip edges sum the lengths of all participants'
traces. They do not measure elapsed time on a board.

* **Speak.** In `speak-01` the release RTL and gate model matched
  the Flow tour byte for byte through UART, I²C, SPI and JTAG on one
  powered chip. All three 22,323-edge recordings have SHA-256
  `a4cacb076ff79221228d60c5ccda0a867a902944a64121c33a3a1c036ecd151c`.
  Separate HX711 comparisons include a 50,000-clock host pause,
  a missing sensor and a program that reads the right value while
  selecting the wrong channel for the next conversion.
* **Cooperate.** Three repair cases, 184,272 chip edges. One
  START bit moved the vacancy from 2 to 4 and the answer from 1
  to 0. Moving a blocker outside its timing window selected job
  3 instead of 2.
* **Survive.** Six cases, 83,118 chip edges. In the split
  `111-000` the dash omits the faulty voter. Every voter saw the
  **same** wire levels at each contact. Devices 1–3 needed
  only the first successful test. Devices 5–7 needed a second
  success too. With one LOW tick the new sinks came too late.
  Omitting the [extra pulse](collective-echo.md#the-program)
  at eight ticks let the earlier sinks release too soon. Neither
  failure needs receiver skew. Delaying a fault at one receiver
  is a [separate control](../programmability/README.md).

The combined `representative-01` stopped at 600 seconds while
building the second ballot network. It remains incomplete. It had
finished both repair networks and the first ballot network. We
kept the unfinished directory, including the executable without a
build receipt. The first check in `representative-quiet-01`
compared a relative testbench path
to the absolute compiler argument and stopped. Resolving the
directory first fixed the inspection.

`representative-quiet-02` and `representative-vote-01` checked
the original source and tool identities, build arguments and
compiled hashes for the three finished groups. They reconstructed
the networks from the programs and decoded every saved row again.
Only the final two ballots required a new build and simulation.
The four network testbenches, stimuli, complete pin files and
decoded rows agree with the RTL tour. The recipe now gives each
act a separate run. The recovery receipt times exclude the work
already done in `representative-01`.

The decoded rows have stable identities independent of local paths.

| Output in `04/build/collective` | SHA-256 |
| --- | --- |
| `representative-quiet-02/quiet.json` | `95ffe6c50e4ce25a206228fcf9b82abf572de3644ca768ac9d566bdfcd276bd0` |
| `representative-vote-01/vote.json` | `e9237b9eb87d5668a43b87c3a4af08a2ba82470d32b8004cacb68cc9fda50908` |

### Release and local pages

`release-rtl-01` regenerated all four release RTL files. They
matched the workflow hashes and passed bring-up simulation in
all three I²C modes. `site-01` checked the retained explorer
recordings and the laboratory display against the RTL tour.
`receipts-01` records the SHA-256 digests of the eight local
reports for this pass, including the two recovered comparisons.

`site-build-01` rebuilt the existing site in the clean checkout.
`site-browser-01` exercised it offline from 320 to 1,360 pixels
at seven widths and followed the reading path with scripts off.
`lab-browser-01` checked the separate local laboratory at seven
widths, including 2,187 layouts for paired votes and their repairs.
Its 72 excerpts covered 63 distinct Python files. This last check
parses the exports. Execution coverage comes from the examples
above. Neither site was published.

### Deferred historical replay

**Deferred for this review.** The 71-suite gate replay, 12 large
RTL suites and exhaustive comparisons with prior files are outside
the focused verification pass. The expectations below were fixed
in `b7ad98b8` before that decision. They are reproduction targets.
For the actual gate checks see the [representative pass](collective-review.md#reproduce-the-representative-gate-pass).

For an initial review use [the short commands](collective-review.md#reproduce-the-central-comparisons).
The full comparison takes several hours. It requires the gate
inputs described there. Supply `NETLIST` and `MODELS` and use a
fresh checkout with those tools available. The tags below are part
of the fingerprint. Run once in a separate shell.

```sh
set -e
set -- --netlist "${NETLIST:?}" --models "${MODELS:?}"
python3.12 -B scripts/check-flow.py --tag pins-flow-01 --prove "$@"
python3.12 -B scripts/check-dates.py --tag pins-dates-01 --prove "$@"
python3.12 -B scripts/check-seven.py --tag pins-board-01 --board "$@"
python3.12 -B scripts/check-seven.py --tag pins-seven-01 "$@"
python3.12 -B scripts/check-collective.py --tag pins-quiet-01 --suite quiet_repair "$@"
python3.12 -B scripts/check-collective.py --tag pins-fold-01 --suite fold_pitch "$@"
python3.12 -B scripts/check-collective.py --tag pins-sni-01 --suite sni_phase --suite sni --suite sni_controls "$@"
python3.12 -B scripts/check-collective.py --tag pins-clock-01 --suite sensor_clock "$@"
python3.12 -B scripts/check-collective.py --tag pins-wait-01 --suite sensor_wait "$@"
python3.12 -B scripts/check-collective.py --tag pins-fast-01 --suite sensor_fast "$@"
python3.12 -B scripts/check-collective.py --tag pins-vacancy-01 --suite date_sources \
  --suite date_exits --suite date_controls --suite return_jobs --suite return_controls "$@"
python3.12 -B scripts/check-collective.py --tag suite-01 "$@"
python3.12 -B scripts/check-collective.py --tag scale-01 --large
```

For `d8520ade` we first computed the expected digests in `collective-clean-04/references-01..03` from the
following earlier attempts. The default and large suites are
`all-01` and `large-01`. For the eleven smaller checks in command
order use

1. `flow-two-03` in `collective-clean-03` and `review-date-05`.
   Both had RTL only. Require identical gate files for those 28 raw
   files and 14 testbenches.
2. `two-pins-02`, `show-cover-01` plus the shorted control from
   `review-wiring-05`, `quiet-pins-01` and `fold-pitch-pins-01`.
3. `sni-phase-02`, `show-clock-05`, `show-clock-07`,
   `show-clock-fast-01` and `language-dates-pins-01`.

The original set contains 5,282 raw files, 977,999,409 bytes.
Some are development runs with uncommitted changes. We compare
the observed bytes without assuming that checking out their commit
reconstructs the runs. To check a fresh replay independently, first
require all thirteen runners to pass, then run this Python from the
repository root. The fingerprint binds every relative path and the
contents of its raw stimulus, pin, reference or testbench file. It
excludes timestamps, compiled executables and receipt metadata.

```python
from hashlib import sha256
from pathlib import Path

top = Path("build/collective")
cases = "board clock dates fast flow fold quiet seven sni vacancy wait".split()
tags = [f"pins-{case}-01" for case in cases] + ["scale-01", "suite-01"]

def fingerprint(*extensions):
    files = {p.relative_to(top).as_posix(): p
             for tag in tags for p in (top / tag).rglob("*")
             if p.is_file() and p.suffix in extensions}
    h = sha256()
    for name, path in sorted(files.items()):
        h.update(f"{sha256(path.read_bytes()).hexdigest()}  {name}\n".encode())
    return len(files), h.hexdigest()

assert fingerprint(".bin", ".hex") == (
    5310, "441d394290746c00073557eac3896388e7dc953142b7bd2cda620bbab0352f19")
assert fingerprint(".sv") == (
    44, "8470d77e5126170edcbe5f662f3314baca5920f8009b5654d102fc030132b0ce")
```

## Evidence custody

### What to keep

| Location | Purpose | Decision |
| --- | --- | --- |
| Git | Programs, generators, assumptions, proofs, local browser source, fixed examples, negative tests, studies and the journal | Keep the full branch history. Check out a named revision to reproduce a historical source. Keep generated Lean checks and raw observations out of Git. |
| Research worktree | `build/collective`, its sibling `collective-inventory-01`, `build/witness/review-witness-01` and `build/validation/collective-clean-01` through `04` | Protect until independent historical recovery and the review are complete. Preserve incomplete directories and exact original names. |
| Local competition inputs | The [December 29 rehearsal](journal.md#2026-12-29--guard-03-rehearsal) in the separate `5fb3` worktree, `guard-dossier-20261229-01`, the private reference CDL, GDS, LEF, gate netlist, release ZIP, receipt, PDK models, toolchain and original timing data | Keep locally available through the competition. The local functional comparison consumes the verified netlist and two models. Timing extraction also needs the guard views and the nine-corner evidence. Preserve licenses and access controls. |
| Fresh reproduction | Four independent local clones, logs, failures and new observations | Keep through review. All four are in temporary storage on the same machine. They provide no durable backup. |
| Possible rebuilds | Lake caches, identified simulators and repeated report renderings | Confirm by rebuilding from pinned sources and inputs. Retain exact run directories until the observations have been restored independently. Nothing is approved for removal. |

The four temporary directories on the review machine are named
`pinwheel-collective-clean-20270102-01` through `-04`. At the end
of this pass `du -sh` reported 349 MiB, 1.7 GiB, 1.7 GiB and
7.9 GiB respectively, rounded. Some caches share blocks. Keep
the corresponding logs in the research checkout with the runs.
The last checkout contains private guard inputs and must remain
private. Temporary storage can expire independently of Git.

### The original run tree

Two full passes over the idle tree agreed on contents, paths, modes
and source identities. Local `inventory-01` in `collective-clean-01`
produced `build/collective-inventory-01/index.json`. Its
SHA-256 is `2aa795defe251a0e46391f4f66ba79cba7657afb14989ed7f1cc65205c7d52a5`.
The separate totals table has SHA-256
`ebb12ea26a0383273b2ad4c1b01d1a3c0b450202083bfdc26843feef77eec9fe`.
Together the two indexes are 24,013,460 bytes. They hold **no payload**.

| Measure | Result |
| --- | ---: |
| Attempt directories | 3,344 |
| Directories including inner folders, excluding the root | 23,229 |
| Regular files | 101,240 |
| Logical bytes | 21,656,533,873 |
| Distinct file digests | 36,261 |
| Bytes counting one file per digest | 13,502,284,869 |
| `.bin` files | 11,578,839,980 bytes |
| `.vvp` executables | 8,889,887,749 bytes |

These counts describe a snapshot. Digest equality says nothing about
APFS block sharing or recoverable disk space. 260 attempts have a
top-level `passed.json`. Many runners use other formats. The remaining
3,084 include three empty directories. Keep `booking-source-01`,
`relative-source-01` and `show-browser-10` as such. Infer no outcome
from an empty directory or a filename.

`inventory-selection-01` used the clean clone's checker and the
independent pin to rehash 18 selected attempts at their **original**
locations, including the three empties, 2,895 files and 1,824,701,110
bytes. [The inventory controls](../../tools/pinwheel-evidence-pack/test_inventory_runs.py)
use small synthetic trees to check relocation, mutation, extra and
missing files, links, wrong pins and a change between passes. The
inventory cannot reconstruct missing observations.

### Which bytes would we need back?

`collective-clean-03/priorities-01` reconciled every attempt's logical
bytes against the frozen inventory. Its private `priority.json` has
SHA-256 `274a914b7a7e00800eaca11cbc7d41f4a0c23125cea2ee4e05de0c0ce1bf1d04`.
This is a Pinwheel-specific classification for planning. Every class
remains protected.

| Contents | Files | Bytes | Recovery requirement |
| --- | ---: | ---: | --- |
| Raw `.bin` observations and `.hex` stimuli or pins | 72,733 | 11,915,521,482 | Historical bytes, including partial traces |
| Source-like files without an identical Git object | 1,495 | 3,532,735 | Preserve with the experiment |
| Text identical to a reachable Git object | 11,469 | 78,009,702 | Preserve path, mode and relationship to its run |
| Other records, including logs, negatives, search inputs and browser captures | 8,704 | 360,070,980 | Preserve unless separately classified |
| Simulators with no adjacent build receipt | 23 | 466,585,517 | Keep in full in all 11 affected attempts |
| Simulators with a successful build command and readable inputs | 551 | 8,423,302,232 | Rebuild candidates, subject to an actual replay |
| Lake outputs of three portable builds | 6,265 | 409,511,225 | Cache candidates, subject to a fresh build |

Source-like files here are Lean, Python, CJS, JS, HTML, CSS, SV and
TOML. Compare Git blob identities against the entire history through
`863db169`. Of those outside Git, 821 are exported Python programs,
506 are simulation sources, 165 are Lean checks and controls, and
three are copies of an early browser inspector. A mutation of a proof
or a bad program can be the only surviving input to a failed run.

For each adjacent `build.json` check the recorded compiler and output
path, successful exit, generated bridge or network file and the RTL
or gate dependencies. Of 551, 454 use the shared RTL, 15 use matching
portable RTL copies and 82 use guard-03 and its two models. The other
23 are in `show-direct-01..06`, `show-echo-01`, `show-fold-01`,
`show-sensor-01..02` and `show-speak-01`. These are classifications of
build inputs. A future rebuild can establish functional reproduction.
It cannot replace an original simulator for a byte-identity claim.

### What can already be recovered

The private catalog in `archive-index` and the mounted **AECM
Portable** volume agree on the two December 28 inventories. Keep
the guard archive and its replay supplement together. Local check
`collective-clean-01/archive-read-01` verified both lists and their
members read-only.

| ResearchArchive directory | Files checked | Bytes checked | SHA-256 of checked list |
| --- | ---: | ---: | --- |
| `2026-12-28-pinwheel-guard-01` | 539 | 12,210,834,103 | `dbf14c0f0a7f77f4f6a66f5bba2e081274eabfc6275d303ed16e2c53e37e0f94` |
| `2026-12-28-pinwheel-replay-02` | 59 | 1,493,096 | `e9f410702000fb43c7dbe71dda9e0395d917d663619488d422049e85f2930698` |

The pins above are for `CLOSING-SHA256SUMS` and `SHA256SUMS`,
respectively. From verified packs we read the candidate ZIP, three
standalone views, private CDL and two model files into memory and
matched their digests. The ZIP itself contains the same three views.
Two timing receipts and nine input tables also match. The subsequent
December 29 rehearsal report digest was absent from the checked
December 28 corpus. Keep the later originals. This selective recovery
does not establish full package recovery, offsite durability or a
working installation of the CAD tools.

The clean source checks have another dependency. The campaign's
pinned support checkout differs from the more recent local one.
`collective-clean-03/intake-check-01` recovered **22** old files
(197,283 bytes) from packs `b001` and `b026` in memory and compared
both Git object identities and SHA-256. Preserve this route to the
exact test inputs. Do not substitute a recent API-compatible release.

### Recovery procedure awaiting authorization

1. Keep the worktree, complete Git history, local logs, private
   competition worktree and successful **and** failed experiments in
   place. In particular keep `two-pins-01`, `two-first-01` and
   `two-pins-02`. The first run has only a [checked prefix](collective-two-wires.md#preserve-the-incomplete-comparison).
   Keep the runs with failing pulse widths, wire swaps and rejected
   inputs even if a later run passes.
2. For a future approved preservation run, stop writers and verify the
   current source and inventory pins. Include the branch
   and its base in a Git bundle and test a fresh clone from it. Select the
   evidence described above. If worktree loss threatens before
   selection is complete, the [whole-build collector](../../tools/pinwheel-evidence-pack/WHOLE_BUILD_RETENTION.md)
   can provide a local safeguard subject to available APFS space.
   Give the temporary checkouts their own mappings. Preserve
   logs and original receipt paths. Keep untracked dependencies private.
   A clone on the same volume still shares a failure mode.
3. For a separate authorized copy to **AECM Portable**, use a new
   collection under `ResearchArchive`. First review access, encryption,
   redistribution restrictions and capacity. Use a reviewed explicit
   scope for this managed worktree. The existing routine archive scope
   does not cover it. Preserve relative paths, modes, empty directories
   and the mapping from original roots. Include the Git bundle, the
   inventory pair, the original run tree and the validation records.
   Preserve later competition data subject to review of its private
   dependencies. Use versioned manifests and keep their digests in a
   separate catalog. Leave the two old collections untouched.
4. Recover into fresh private directories with the source unavailable.
   Check every object and the complete [relative inventory](../../tools/pinwheel-evidence-pack/WHOLE_BUILD_RETENTION.md#inventory-a-set-of-runs-without-copying-them)
   against the recorded independent digest. Refuse missing, extra or
   changed files. Recheck the saved failure prefix and compare a newly
   executed success and failure to the saved observations. For release
   inputs recheck the ZIP, extracted views and model identities using
   the current repository tools. Never run an archived executable just
   because its bytes were recoverable.
5. Record what was restored, missing or merely regenerated. Keep the
   original while any mismatch, review need or backup gap remains.
   **Independent recovery of this investigation is open.** There is
   no recommendation or authorization to delete any of it.
