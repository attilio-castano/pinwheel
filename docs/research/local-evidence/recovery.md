# Recover Pinwheel without the original worktrees

December 14, 2026. The source baseline is `b8a21c3f`. Use a current clone for
new work and this procedure to recover historical identities. These private
files were tested locally. A clone alone lacks the release and older evidence.
For current fabrication decisions see [status](../status.md).

## Restore source first

Set `ARCHIVES` to the absolute path of the recovered archive collection. Run
in a fresh, empty directory, outside any checkout. Use Bash, Git, Python 3.12+
and shasum. Check pins against a trusted copy of this guide before opening
the bundles. Keep the three existing bundles intact. The fourth is a small
incremental bundle with prerequisites from the others.

```bash
set -eu
E="$ARCHIVES/2026-12-14-source-and-release"
N="$ARCHIVES/2026-12-14-recovery"
old="$ARCHIVES/pinwheel-evidence-2026-10-20/history/streaming-tt-original-99f75b65.bundle"
rc="$ARCHIVES/pinwheel-research-2026-10-26/pinwheel-research-2f0524c.bundle"
check() { printf '%s  %s\n' "$1" "$2" | shasum -a 256 -c -; }
check 05a2be07f33ec5a401f87876336b2e7fb31c62ad7e6cb1a6e73822ca4fa7bf8a "$old"
check 198dcf8a21c8184aec6472dda856eabb9b0692b7d2f4b7a00257ce2f63fa1caf "$rc"
check bc55f3ecbb0c497b5c71053ad8fb4a9db8d85d7992c150249a1eac8a95f35e4e "$E/SHA256SUMS"
(cd "$E" && shasum -a 256 -c SHA256SUMS)
check bcb6b0e842f8a13716a35979e0baf18d2a54ec634a168da5c22407e3283fccd8 "$N/continuation.bundle"

mkdir recovered
git init -q recovered
i=0
for f in "$old" "$rc" "$E/source.bundle" "$N/continuation.bundle"; do
  git -C recovered bundle verify "$f"
  git -C recovered fetch "$f" "refs/heads/*:refs/remotes/set$i/*"
  i=$((i+1))
done
git -C recovered switch --detach b8a21c3f
git -C recovered fsck --full
git -C recovered rev-parse 'ttihp27a-entry-source^{}'
```

The tag resolves to `a305a4b339767e80719c9720a12ced7345b0e814`. The
[legacy catalog](archive.json) and [curation catalog](streaming-8x4-curation-20261026/source-catalog.json)
also have existing verifiers. To reproduce the full inventory checks in
separate empty destinations, continue in the same shell.

```bash
python3 -B recovered/scripts/local-evidence.py verify --bundle "$old" --repository "$PWD/legacy.git"
python3 -B recovered/scripts/local-evidence.py restore --repository "$PWD/legacy.git" --destination "$PWD/legacy" --all
python3 -B recovered/scripts/streaming_8x4_source_recovery.py verify --bundle "$rc" --repository "$PWD/rc.git"
python3 -B recovered/scripts/streaming_8x4_source_recovery.py restore --repository "$PWD/rc.git" --destination "$PWD/rc"
```

Both restores passed, covering 8,610 indexed payloads and 3,628 source files
respectively. The 85 deferred files are part of the latter source recovery.
The 20 additional drafts match the files added in `3a4dc3a7`.

### What the Git comparison establishes

At the baseline, the restored history included all 414 commits reachable
through local refs, worktree heads or reflogs but absent from the published
branch histories, plus two unreachable commits found by Git fsck. This is
a count of commit identities, not independent results.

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
used above, with Bash globstar enabled, run

```bash
shopt -s globstar
git clone -b switch-review "$E/source.bundle" witness
cp "$E"/november-graphs/**/miswire-hierarchy-3-5-3-17/{Design,Graphs}.lean witness/
cp "$E"/review-files/**/WideMiswire.lean witness/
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
