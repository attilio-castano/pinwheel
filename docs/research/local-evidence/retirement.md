# Pinwheel retirement decisions, December 14, 2026

Read the [recovery drill](recovery.md) first. **No deletion is authorized by
this record.** The private files remain on the development machine. Losing
all the checkouts would leave the selected history and frozen candidate
recoverable from those files. Losing the whole machine could still lose
the only known copy of some of them.

## Establish separate custody first

After authorization, use an encrypted volume on the external drive. Create a
new dated directory under `ResearchArchive/projects/pinwheel/`. Copy just
the two December directories and the two specified October bundles with
their relative paths intact. Include a separate copy of this guide and
[the recovery instructions](recovery.md) with the reviewed Git revision.
Keep the checksum pins in the reviewed repository independently of the
drive. The payload is 126 files, 750,905,530 bytes before the guides.

Eject and remount, then restore **from the drive** to empty scratch with the
working directories inaccessible. Check every pin, all 1,079 commits by
the recorded import and fsck, payload indexes, patch, rehearsal, negative
control and Lean witness. Record the device, date, guide revision and
results. Repeat on a second host before retiring runtime dependencies.
Leave the drive offline. Add one encrypted, geographically separate copy
of the same private set with a separately recoverable key. Git hosting
covers published source only. The November archive describes a drive
copy, but its current contents were not verified. No drive was changed.

The historical baseline remains fixed. Preserve new work through normal
commits and the [lifecycle policy](../README.md#artifacts-and-closeout).
For a new material result, update its owning study and transfer only the
new source or evidence needed for that result.

## Cleanup record

December 14, 2026, starting at `e72a7d0a`. The inventory below is the
pre-cleanup plan. The new baseline including the recovery supplement was
51.761 GiB private. All 126 selected recovery files passed their pins
or the pinned emergency inventory before retirement.

The first batch retired **3.799 GiB** (4,079,230,976 private bytes).

- Removed only top-level `.lake/build` in 2afe, 8dce, 14fc and
  ios-a0f56c06. The module sources remain and Lean 4.33.1 is installed.
  Keep primary and Claude caches. Both contain compiled modules with
  missing source, including Readback Bitblast and KernelBV. Two primary
  preflight directories also link into that cache.
- Removed the two extracted architecture dependencies. Fresh extractions
  matched all 10,445 packaged files and links, including executable modes.
  The sole extra was Python bytecode. Fresh GCC reported 15.2.0. Both
  [pinned archives](../../../tools/architecture_tests.json) remain in
  `build/architecture-tests/dependencies`. The
  [runner](../../../scripts/architecture_test_check.py) can extract them
  again. Historical reports retain their original paths.

The second batch retired **1.381 GiB**.

- Removed three idle detached worktrees through Git without force.
  Every file matched `origin/main` ancestry, with single-entry reflogs
  and no ignored or untracked files. The exact revisions were `b2ca675d`
  (1873), `31eafb4a` (d16c) and `dd4576a5` (ios-59aa47ee).
- Retired five temporary exports after matching all source files to
  published commits. Lanes matched `4148ac20eb`, typed hierarchy
  `5de1a363e8`, typed module `92ab6a22f2`, Ready `b48aaf418d` and SPI
  `22ca15c453`. Their seven top-level reports recorded passes. Generated
  proofs and controls were inspected, and all 20 Ready image certificates
  regenerated identically. The cited SPI trace was verified in
  `legacy-and-probes` by digest `1637829b…`. Recompute these development
  runs from source if needed. Their exact scratch logs were disposable.
- Keep the interrupted Ready TX export with incoming links, the failed
  and retried cold-boot export, and the Ethernet export referenced by
  replay reports. Each needs a separate dependency or failure review.

## How much space was at stake?

Mac snapshot before the new 0.338 GiB supplement, including the 0.197 GiB
emergency copy. Across 54 registered worktrees, the extra residue and
archives, regular files totaled 58.053 GiB apparent, 59.386 GiB allocated
and **51.423 GiB private**. Counts use APFS private size once per inode.
Shared extents, snapshots, concurrent writes and filesystem overhead make
actual free-space changes uncertain. Docker and shared Lean installs are
outside this estimate. Recheck private size and free space before and
after each batch. Child rows and parent totals must not be added together.

| Cumulative scenario | Private GiB | Condition |
| --- | ---: | --- |
| Idle caches and two extracted dependencies | 4.37 | Recheck users, local changes and archive hashes |
| Also eight temporary source copies | 6.41 | Confirm generated differences and no live references |
| Also the 42 review worktrees | 9.79 | Separate custody, owner release and dirty-state checks |
| Also the two November 7 and 14 build families | 23.28 | Close the hardware holds below |
| Also November 23 completed builds | 26.18 | Explicitly relinquish the residual historical outputs |

These are staged opportunities. Only the first row is ready for routine
cleanup approval after an idle check. The last two rows depend on which
historical questions must remain answerable. Additional holds below
are excluded from these scenarios.

## Working directories

Worktree IDs are the unique directory prefixes from `git worktree list`.
Use that command to locate them again. Inspect `git status --porcelain -uall`,
ignored files, refs, open files, jobs, symlinks and nested worktrees
again. Reconcile every change since this snapshot. Remove a registered
checkout through Git only after it is clean and released. Stop on new work,
locks or a dirty checkout. Do not force removal or bulk-delete a build root.

| Location | Private GiB | Disposition and evidence |
| --- | ---: | --- |
| Primary, total | 14.782 | Keep main, shared Git metadata (0.199), active tools and this project's source. Includes the Claude worktree and primary build rows below. |
| Primary `build`, total | 12.013 | Contains active dependencies and nested checkouts. Split by the next five rows. |
| `architecture-tests/dependencies` | 2.541 | Extracted xPack GCC (1.489) and RISC-V tests (0.636) matched local pinned archives apart from bytecode. Keep the 0.415 of tarballs and metadata for now. Reextract and check before the next run. |
| `*-source.*` and `*-source-only.*` | 2.046 | Eight scratch trees for Ready, Ready TX FIFO, Ethernet, SPI, cold boot, typed module, lanes and typed hierarchy. Source blobs matched published history. Inspect generated proofs and controls once more, then retire scratch. |
| `review-worktrees` | 3.383 | 34 detached and eight attached. Source identities restored, including Ready and fractional revisions. Review exceptions below. |
| `tools` | 0.604 | 3.139 allocated, shared with 2afe. A workload used the primary CAD installation. Keep it. The tarball supported the simulator drill. Do not charge its shared files twice. |
| Remaining primary build | 3.439 | Includes typed SPI, stream hardware, ISA reference, memory and switch runs. Reports and selected probes survive. Hold exact failures pending comparison with owning studies. Rebuild generated graphs and simulations under fresh names. |
| Claude `hardware-abstraction-layers` | 2.216 | Includes 1.830 of importer, protocol and validation outputs. History at `7d257b36` survives. Keep until the owner reviews ignored witness and failed-run coverage. |
| `5ff7` | 18.209 | Release review `e987dc8a` recovered. Its 18.130 build is detailed below. Keep as a unit until dependent tools and receipts have alternatives. |
| `ios-a0f56c06` | 2.504 | Build 2.117, including processor-core artifacts 1.765 and decoder probes 0.125. Source and selected probe scripts and Lean inputs survive. Confirm failed proofs can be explained without generated traces. |
| `2afe` | 0.972 | Tree equivalent on main. Explorer helpers, notes and retiming probes selected. Compare any unmatched screenshots or recordings before retiring. CAD share counts as zero here. |
| `8dce` | 0.923 | USB history and protocol inputs, reports and traces restored. Build 0.266 includes disposable VVP executables. Check remaining failed cases before retiring. |
| `pinwheel-curated-8x4` | 0.484 | Build 0.407 includes a redundant source restore and validation. The cited review report and full source restore passed. Check for remaining unique diagnostic logs. |
| `c6eb` residue | 0.172 | Unregistered validation residue under `hold-repair-01`. Inspect linked headers and consumers first. It does not recover the missing Design A packet. |
| `14fc` | 0.170 | Timing intake and boundary probes in emergency copy, exact source recovered. Review remaining scratch, then release. |
| `1873`, `d16c`, `ios-59aa47ee` | 0.086, 0.084, 0.082 | Detached at `b2ca675d`, `31eafb4a`, `dd4576a5`. Source recoverable. Confirm idle, clean and no ignored notes before retirement. |
| `15d4` | 0.086 | Keep the current recovery worktree. |

The cache estimate includes only the top-level `.lake/build` directories
of primary, Claude, 2afe, 8dce, 14fc and ios-a0f56c06 (2.24 GiB together).
It excludes package sources and all review or temporary trees. Check the
pinned compiler is available first.

The review group includes accelerator (0.906), typed switch (0.317),
FIFO (0.317), flat switch (0.237), fractional and Ready checks, and
individual review copies. Four were dirty. Compare `pr22-clean` graph
and hardware to `2017cc7c`, Ready clean source to `9e55e1bb`, and
`pr22-explorer` to the six reconstructed files. Resolve the edits with
the owner. Retain the miswire witness and its graph together.

## Hardware holds within 5ff7

| Build family | Private GiB | What survives and what would be lost |
| --- | ---: | --- |
| `8x4-hold-cap-20261107` | 9.458 | Trial 02 is 8.405, including power DC 3.454, timing 1.312, rehearsal 1.231 and PG 0.309. Exact frozen views, ODB, verifier, coverage, rail data and parent model survive. Keep the PDK installation (0.956 within this family) until reacquisition works. Resolve path-bound runners or explicitly give up in-place reruns before releasing the rest. |
| `8x4-jane-street-entry-20261114` | 4.032 | Release and behavior evidence survived. Stock experiments account for about 2.83, including `clean-tt-04` at 1.211. Check the retained overflow, detailed-route logs and marker exports cover intended comparisons. Releasing the rest loses intermediate databases and some stop states. |
| `e982-fanout-20261104` | 2.223 | Earlier ECO, signoff and rehearsal. Preserve the exact predecessor comparison if still cited. Check the separate timing pair before dropping any unique predecessor views. |
| `tt-rehearsal-20261104` | 1.245 | Predecessor packaging and launch scripts. Selected helpers survive. Verify the old package identity separately or explicitly retire its replay requirement. |
| `e982-whole-route-20261104` | 0.542 | Earlier routing comparison. Keep unique failure receipts until their inputs and conclusions are matched. |
| Other build material | 0.630 | Includes fill, check, G4, attachment and acceptance. The acceptance packet and TT0004 reference inputs survive. Check remaining predecessor records individually. |

## Older archives

The pre-December archives occupy 12.67 private GiB. Exact directory names
appear in the [recovery guide](recovery.md) where needed for restore.

| Archive | Private GiB | Decision |
| --- | ---: | --- |
| October 20 evidence | 6.972 | Keep `history/all-refs.bundle` (0.139). The narrow bundle duplicates its source but is pinned by the old verifier. Keep until retiring that file-level contract. SQLite (6.340) holds ignored runs and checkpoints beyond the extracted patches and receipts. |
| October 20 round 2 | 1.838 | SQLite (1.813) contributes additional build roots and Git objects. Source recovery passed. Keep both databases while October 22 whole-tree reconstruction matters. |
| October 22 recovery | 0.091 | Reconstruction metadata binds both databases. It has no independent ability to recreate the old build. Retire the three together only after reviewing residual cited physical checkpoints, run logs and negatives. |
| October 26 research | 0.051 | Keep the original `2f0524c` bundle. The verified bare mirror is reproducible. The 20 drafts match Git. Keep catalog and verification receipts until legacy references are resolved. |
| November 4 e982 timing pair | 0.479 | Different GDS. Existing restore receipt covers files, without a native rerun. Retain for predecessor comparison pending the 5ff7 review. |
| November 15 EQY stack | 0.348 | Historical tool fallback. Earlier isolated restoration passed, proof rerun untested. Keep until another compatible installation reproduces the required proof. |
| November 23 completed builds | 2.892 | All 96,684 inventory entries checked. The miswire graph and selected cited reports survive separately. Remaining bulk is generated output. Recheck any exact historical comparisons and the earlier drive copy before release. |
| December 14 emergency and supplement | 0.197 + 0.338 | Keep both intact. The two October bundles above are also required. |

## Unresolved evidence

No matching payload surfaced for the [Design A portable inventory and
replay](../current-a-replay.md#recorded-local-replay) (`0f9b8ac0`,
`b9896d86`, `73fbc19a`), the [design acceptance report](../journal.md)
(`1adca18c`) or the [October RC component readback and composite
audit](../streaming-8x4-curated-pr-20261026.md) (`00e7efa9`, `4d75e83d`).
The search included local build material, archive indexes, both database
object stores and recovered Git blobs. Search the external historical
inventories by full digest when authorized. A missing artifact remains
unverified. If repeating the experiment, issue a new receipt.

The small collection intentionally omits most intermediate routes,
installed environments, obsolete worker snapshots and regenerated proof
outputs. A clean source-to-GDS build, full historical CAD and formal runs,
native extraction and power solves, and recovery from a different machine
have not been demonstrated. Keep these limitations separate from the
successful local verification of the frozen candidate.
