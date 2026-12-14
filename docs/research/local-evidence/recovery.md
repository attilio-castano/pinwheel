# Recover Pinwheel without the original worktrees

December 14, 2026. The source baseline is `b8a21c3f`. Use a current clone for
new work and this procedure to recover historical identities. These private
files were tested locally. A clone alone lacks the release and older evidence.
For current fabrication decisions see [status](../status.md). For separate
custody, missing records and cleanup gates see the [retirement plan](retirement.md).

The selected set is **750,905,530 bytes (716.12 MiB) in 126 files**.
Keep both December directories below in full and just the two named
October bundles at their relative paths. Of this, 363,039,938 bytes
were added in `2026-12-14-recovery`. Keep this guide separately with
its Git revision. It postdates the historical baseline.

## Restore source first

Set `ARCHIVES` to the absolute path of the recovered archive collection. Run
in a fresh, empty directory, outside any checkout. Use Bash, Git, Python 3.12+
and shasum. The evidence steps also use tar, unzip and zstd. Check pins
against a trusted copy of this guide before opening
the bundles. Import in order. The last three bundles have prerequisites.

```bash
set -eu
E="$ARCHIVES/2026-12-14-source-and-release"
N="$ARCHIVES/2026-12-14-recovery"
old="$ARCHIVES/pinwheel-evidence-2026-10-20/history/all-refs.bundle"
rc="$ARCHIVES/pinwheel-research-2026-10-26/pinwheel-research-2f0524c.bundle"
check() { printf '%s  %s\n' "$1" "$2" | shasum -a 256 -c -; }
check 234f9368782fdc3c0b19f21b1b707dbf0c405d820b12a8bb615386fdba476794 "$old"
check 198dcf8a21c8184aec6472dda856eabb9b0692b7d2f4b7a00257ce2f63fa1caf "$rc"
check bc55f3ecbb0c497b5c71053ad8fb4a9db8d85d7992c150249a1eac8a95f35e4e "$E/SHA256SUMS"
(cd "$E" && shasum -a 256 -c SHA256SUMS)
check bcb6b0e842f8a13716a35979e0baf18d2a54ec634a168da5c22407e3283fccd8 "$N/continuation.bundle"
check 9ddcfdefe636b20a049e70c4b163691126999aeeb4e5337e78bb3e1e604720f0 "$N/october.bundle"
check e4720fc0bd27d0567986cfb79b960efd739d8334e0e5189ecd23a45e132a7dfc "$N/branches.bundle"

mkdir recovered
git init -q recovered
git -C recovered bundle verify "$old"
git -C recovered fetch "$old" 'refs/*:refs/old/*'
i=0
for f in "$rc" "$E/source.bundle" "$N/continuation.bundle" "$N/october.bundle" "$N/branches.bundle"; do
  git -C recovered bundle verify "$f"
  git -C recovered fetch "$f" "refs/heads/*:refs/remotes/set$i/*"
  i=$((i+1))
done
git -C recovered switch --detach b8a21c3f
git -C recovered fsck --full
test "$(git -C recovered rev-list --all --count)" = 1079
git -C recovered rev-parse 'ttihp27a-entry-source^{}'
```

The tag resolves to `a305a4b339767e80719c9720a12ced7345b0e814`. The
[legacy catalog](archive.json) and [curation catalog](streaming-8x4-curation-20261026/source-catalog.json)
also have existing verifiers. To reproduce the full inventory checks in
separate empty destinations, continue in the same shell.

```bash
git init -q --bare legacy.git
git -C legacy.git fetch "$old" refs/heads/codex/streaming-tt-evidence-20261019:refs/heads/evidence
python3 -B recovered/scripts/local-evidence.py restore --repository "$PWD/legacy.git" --destination "$PWD/legacy" --all
python3 -B recovered/scripts/streaming_8x4_source_recovery.py verify --bundle "$rc" --repository "$PWD/rc.git"
python3 -B recovered/scripts/streaming_8x4_source_recovery.py restore --repository "$PWD/rc.git" --destination "$PWD/rc"
```

Both restores passed, covering 8,610 indexed payloads and 3,628 source files
respectively. The 85 deferred files are part of the latter source recovery.
The 20 additional drafts match the files added in `3a4dc3a7`. The October
helper's separate `verify` command pins a narrower 148,580,352-byte bundle.
That file also passed its own verifier. The procedure above uses the wider
bundle and the same restore-time tree, Git blob and payload checks.

### What the Git comparison establishes

At the baseline, the restored history included all 414 commits reachable
through local refs, worktree heads or reflogs but absent from the published
branch histories, plus two unreachable commits found by Git fsck. This is
a count of commit identities, including revisions of the same work.

The October all-refs bundle contributes 114 more commits than restoring
only `99f75b65` with the other source bundles. Reopening the two October
databases' Git objects yielded three further commits. The small
`october.bundle` preserves `4742f6a7` (relocation) and the earlier
Explorer sequence `86524f1c` → `dcc88bcb`.
Finally six published branch tips add 91 commits to the offline set,
including the USB and curated histories. These comparisons overlap the
local and published histories. The final union is 1,079 commits.

- `cd11963e` and `550d06f5` have the trees of `c728035d` and `b2ca675d`.
  The three local commits after `18b8e45b` on the release branch, five on
  the fractional branch and four on the detached Ready line have patch
  equivalents on main. Exact identities still resolve for old receipts.
- The `7f0910aa` and `c891915b` trees differ in four documents including
  provider drafts. The older Explorer history and the pre-amendment memory
  and reactive commits (`071bf724`, `38519d56`) also survive. The latter two
  differ from their successors in journal or axiom-audit files.
- Two dirty review checkouts matched `2017cc7c` and one matched `9e55e1bb`.
  The remaining Explorer patch is relative to `2017cc7c` and differs from
  reflog commit `3c5ed89f`. Follow `$E/README.md` in another fresh directory
  to recover the six edited files. All six matched the saved bytes.

### Recheck the ignored switch counterexample

Use the pinned Lean 4.33.1 tools. The generated graph and the handwritten
witness come from different collections. In the empty parent directory
used above, run

```bash
git clone -b switch-review "$E/source.bundle" witness
review=accelerator-checks.Z9Skv2/switch-final/build
graph="$E/november-graphs/build/review-worktrees/$review/switch-hierarchy-artifact/accelerator-c249ebca"
cp "$graph"/hierarchy-3-5-3-17/miswire-hierarchy-3-5-3-17/{Design,Graphs}.lean witness/
cp "$E/review-files/$review/accelerator-wide-miswire-witness/WideMiswire.lean" witness/
(
  cd witness
  lake build Pinwheel.Hardware.Switch.Certified Pinwheel.Hardware.Switch.Export Pinwheel.Hardware.Artifact
  export LEAN_PATH=".lake/build/lib/lean:."
  lean -o Design.olean Design.lean
  lean -o Graphs.olean Graphs.lean
  lean WideMiswire.lean
)
```

From a cold checkout at `567500dd`, Lean proved the mismatch between
`Source.v287` and `RTL.n560` with inputs 1 and 7 asserted, using only
`propext`, `Classical.choice` and `Quot.sound`. Changing the witness to
all zero in a disposable copy made `decide` reject the inequality. This
checks the particular miswired graph, without certifying other designs.

## Open the evidence in a fresh directory

Continue in the same Bash shell. Use zstd with the indicated window size.
The system tar reader alone failed to open the large-window stream. Use
empty destinations. Identical files in each tar can be hard links. Treat
them as read-only and copy any inputs before changing them.

```bash
set -o pipefail
check 18eb03b6ca92fa07b46a23e457db2ab0d84eb68901c88dded22a9a1f56e3ef6f "$N/frozen-evidence.tar.zst"
check 88821d878270728fad7476a8491377b7b3c66497f2ef8cc65154c9d9e473ed00 "$N/frozen-evidence.sha256"
check a003dcc376340120afa39cdc0acdc5e4241417702e53f6fbbdb96cd6ccd97366 "$N/legacy-and-probes.tar.zst"
check 30ebf9bd4edbec84b85c83a567b762ea4bff13d1dfec9aee25a3cd4ef66d1806 "$N/legacy-and-probes.sha256"
check 365530e745ba639cd2ee360d548720ed49b61ca9cc1b2a81c0c766f6ab3ce7c0 "$N/uncommitted.tar.zst"
check 2f90a9019bb6e8873a22685cd62228832d67343dfa2cc1472ebad434d386f903 "$N/uncommitted.sha256"
check ebc7550225633d562868062c54cd5d4e1031cb91320bee704c9c9a878e0ed107 "$N/protocols-and-reports.tar.zst"
check 6ede01277563112739b907dff2d8ab457543dd6eed43aecac499ac50d5216bce "$N/protocols-and-reports.sha256"
for name in frozen-evidence legacy-and-probes uncommitted protocols-and-reports; do
  mkdir "$name"
  zstd -dc --long=28 "$N/$name.tar.zst" | tar -xf - -C "$name"
  (cd "$name" && shasum -a 256 -c "$N/$name.sha256")
done
R="$E/release-5ff7"
hold=8x4-hold-cap-20261107
entry=8x4-jane-street-entry-20261114
tar -xzf "$R/$hold/trial-02/rehearsal-01/pinwheel-8x4-hold-cap-rehearsal.tar.gz"
python3 -B bundle/source/scripts/streaming_8x4_hold_cap_rehearsal.py verify "$PWD/bundle" \
  --manifest-sha256 0533dfb6c6ddf203a43f8b2a5cd67a399e6deb1a3afa2911a1d0b00646b4158f
unzip -q "$R/$entry/release-01/release-overlay.zip" -d overlay
unzip -q "$R/$entry/release-01/tt_submission-local-preview.zip" -d preview
unzip -q "$R/8x4-tt-acceptance-20261115/packet-01/pinwheel-8x4-ttihp27a-acceptance-review.zip" -d acceptance
(cd acceptance && shasum -a 256 -c SHA256SUMS)
check d4cd48f0919ac47ec4b2ceb061bc5dc6a217ce730b02b819a6b7e09d9e73c832 \
  overlay/release/tt_um_pinwheel_streaming_ready_d2.gds
```

The emergency copy binds four distinct deliveries. The rehearsal contains
the frozen database, physical views, evidence and verifier. All 2,398
members matched, including 2,050 source files checked against the Git tag.
Changing bytes in a scratch GDS caused verification to fail. The release
overlay is for continuation, the preview records local packaging and the
[acceptance ZIP](../streaming-8x4-ttihp27a-acceptance-20261115.md) records
the review submission inputs. Its 22 payloads passed. All 19 paths in
`release-01/handoff.json` matched by taking relative paths from the overlay
and preview and mapping `views/*.power.v` to `acceptance/extraction/`.
Preserve the adjacent precheck records. None establishes hosted acceptance.

The smaller indexes are for historical investigation. Search by SHA-256
or name. `legacy-and-probes` holds 1,764 distinct files, including 170
documentation-linked records, patch history, experiment scripts, decoder
probes and the I²C witness. Only one path per selected digest was kept.
`uncommitted` holds 139 distinct Git blobs from unreachable objects.
The parent directory of each file is its Git object ID. Check it with
`git hash-object --no-filters FILE`. Names are hints from surviving trees.
Seven lacked a name. Neither collection is a buildable source tree.
Review drafts before use. They have no inferred author, order or proof status.
`protocols-and-reports` holds 49 paths, including USB model inputs,
protocol traces and five cited validation and processor reports. CAN,
Ethernet and both PS/2 gate traces matched their RTL counterparts.

### Which results can be checked again?

The frozen supplement restored 1,505 paths with 1,091 distinct SHA-256
values. Paths below are relative to `frozen-evidence`. Use the trial under
`$hold/trial-02` and the release experiments under `$entry`. Read absolute
producer paths as provenance. Match the digest to an extracted file using
the supplement index and the rehearsal manifest before running a tool.

- **[Timing](../streaming-8x4-hold-cap-timing-coverage-20261111.md)**.
  Keep the constraints, libraries, RC rules, extraction inputs, SPEFs, logs
  and endpoint expectations. In `timing-coverage-01`, all nine logs gave
  the saved coverage via `parse_coverage` in
  `scripts/streaming_8x4_hold_cap_timing_coverage.py`. A separate OpenSTA
  replay produced nine byte-identical logs. The constraint sensitivity
  matters. In `timing-sensitivity-01/MAX-nom_fast_1p32V_m40C.log` the
  `ui_in[3]` minimum changes from +0.038855 ns to −0.001145 ns for
  `early_160`. The ITF comparison and intake records constrain further
  investigation. Extraction was not rerun. Qualified models and interface
  constraints remain open.
- **[Static power](../streaming-8x4-hold-cap-ir-em-20261112.md)**.
  Under `power-dc`, start with `ir-em-readback.json`,
  `goal-workload-readback-01.json` and `goal-i2c-asymmetric-readback-01.json`.
  For each case, match the request, native readback and listed outputs
  by hash. Join the two rail voltage CSVs by instance and minimize VPWR
  minus VGND. All 12 minima matched across 98,904 instances each, including
  1.157631 V for `goal-uart-01`. The restored
  `streaming_8x4_hold_cap_ir_readback.py` function `electrical_edges`
  reproduced all 24 segment summaries from SPICE and current CSV, using
  the request's sheet scaling and 20 Ω per cut. This rechecks solver
  exports. It does not repeat the native solves or qualify EM.
- **[Attachment](../streaming-8x4-hold-cap-parent-attachment-20261115.md)**.
  Keep TT0004 OASIS, reference configuration and geometry, projected source
  coordinates and resistance assumptions alongside the workload activity,
  terminal currents, restamps and shared-feed bounds. They allow inspection
  of which assumptions drive the result. The reference parent is a proxy.
  Actual slot, contacts, simultaneous neighbors, dynamic supply and thermal
  conditions still require new evidence.
- **[Behavior](../streaming-8x4-jane-street-behavior-20261115.md)**.
  All 14 wire traces in `behavior-02/receipt.json` matched their hashes
  (513,297 edges including the sampler mutation). The 13 positive hashes
  matched the recorded RTL comparisons. Exact and RTL successive-upload
  traces agreed byte for byte across 22,323 edges. These are trace checks,
  separate from regenerating the full suite or proving correspondence.
- **Stock routing failure**. The bounded replay's two marker exports,
  logs, geometry samples and reconciliation in
  `clean-tt-11-stock-drt-markers/post-route-readback` survive. The final
  export has 20,010 rows. This is evidence of a different implementation's
  congestion. Preserve the comparison without requiring its whole run
  directory. No new route, signoff, formal equivalence or board run was made.

### Repeat the two native demonstrations

For OpenSTA, use the ARM64 LibreLane image pinned in
`scripts/streaming_8x4_e982_native.py`. For each case in the coverage
request, populate a fresh read-only `/work` mount at the specified
`input_sha256` paths by digest, including the netlist, SDC, SPEF and
Liberty files. Copy `probe.tcl` to its root. Check the image's remaining
input hashes and `sta_sha256`. With the case's `env`, the image PATH,
`HOME=/tmp`, `LC_ALL=C` and `_TCL_ENV_IN=/dev/null`, run
`sta -no_splash -exit probe.tcl` from `/work`. Compare stdout followed
by stderr to `MODEL-CORNER.log`. The drill used the installed image
offline with no original checkout mounted. Reacquiring that image on
another host remains untested.

For a fresh simulator model, set `CAD` to the absolute location of the
unpacked OSS CAD Suite. The drill used the Darwin ARM64 20260913 tarball
with SHA-256
`9d9a5401e2671d114c63b9354d2f4fdf4e9c43acfcf479dbe8f00928daffeb10`.
Use the tools in a scratch environment. The archive came from the local
tool cache. Neither the image nor the tool cache is in the recovery set.

```sh
models=$(dirname "$(find "$PWD/frozen-evidence/$hold" -name sg13cmos5l_udp.v -print)")
python3 -B recovered/scripts/streaming_8x4_timing_boundaries.py "$CAD/bin/vvp" host \
  --release "$PWD/overlay" --models "$models" --iverilog "$CAD/bin/iverilog" --out "$PWD/new-model"
```

Both phases reproduced the [host boundary](../streaming-8x4-timing-envelope-20261203.md).
Offsets −1 and +1 were accepted. Offset zero produced framing rejection
followed by successful retry. This is a fresh pinned netlist simulation.
