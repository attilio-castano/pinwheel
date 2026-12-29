# Receipt-bound local evidence packing

## Recover a reviewed timing measurement

Use [timing.py](timing.py) for one settled 8×4 derivative with the
[guard-03](guard-03.json) receipt layout. It shares the native packer's
streaming byte checks. The timing selection and compressed pack have
their own schemas. The native `pack.py` and its index-only mode are
described [below](#native-job-receipts).

Run from the repository root with Python 3.12 or newer. Set `prior_build`
to the existing source `build/` and `new_pack` to an unused directory name
outside the experiments. Use canonical paths with existing parents on
trusted private storage. Confirm the intended volume is mounted. Avoid
active jobs and concurrent edits. The tool rejects symlinked paths and
existing targets, and never creates a missing volume parent.

```sh
tool=tools/pinwheel-evidence-pack/timing.py
selection=tools/pinwheel-evidence-pack/guard-03.json
selection_sha=343f98e6e099ced32013eea6f1de33b706e15b99dccaf8abfebf533a3c2fd491
python3 -B "$tool" plan --build "$prior_build" \
  --selection "$selection" --selection-sha256 "$selection_sha"
python3 -B "$tool" collect --build "$prior_build" \
  --selection "$selection" --selection-sha256 "$selection_sha" --out "$new_pack"
```

`plan` reads pinned metadata and estimates sizes from file stats.
`collect` rechecks the saved measurement, hashes each origin including
duplicates, writes one gzip stream per distinct raw SHA-256, and verifies
the stored and inflated bytes. It writes `seal.json` last. Record its
emitted **seal_sha256 separately** with the checker revision and retrieval
location. Use a trusted record for this pin. A hash read from the same
pack alone cannot establish its origin. Protect the pack as private
evidence. Original logs and receipts can contain historical absolute paths.

To recover, set `pack_path` to the complete pack, `seal_sha` to the
independent pin and `workspace` to a fresh directory name outside the pack.
Use the matching tracked `scripts/` and `tools/pinwheel-evidence-pack/`.
No original checkout, running worker, Docker image or network is needed.

```sh
tool=tools/pinwheel-evidence-pack/timing.py
python3 -B "$tool" verify --pack "$pack_path" --seal-sha256 "$seal_sha"
python3 -B "$tool" restore --pack "$pack_path" --seal-sha256 "$seal_sha" --out "$workspace"
python3 -B "$tool" replay --workspace "$workspace" --seal-sha256 "$seal_sha"
```

- `verify` checks the seal, every object and the dependency map reconstructed
  from the archived receipts. A missing object error gives its digest and
  an experiment path that needs it. Reconnect the volume or supply another
  complete copy with the same pin.
- `restore` repeats verification before creating a private workspace. It
  recovers exact file bytes at the declared relative paths under `build/`,
  including the selection at `build/timing-selection.json`. Aliases get
  independent files. File modes, timestamps and inode identities are new.
- `replay` needs only the workspace and checker. It verifies every restored
  file, reopens the route, extraction and timing evidence and checks the
  endpoint matrix, SDF hashes and saved screen choices. It executes no
  archived code. The original runtimes, GDS, parent measurements and full
  per-pin study remain separate requirements for broader claims.

The limit is 512 files and 2 GiB logical data, with 4 MiB per seal or
dependency document. Budget unique raw bytes for collection and full
logical bytes for restore, each with a further 2 GiB free. Use a new name
after interruption.
Treat an attempt as incomplete until the external pin verifies. There is no
in-place repair, shared store, automatic retirement or power-loss guarantee.
Keep the original evidence protected. See the [recovery measurements](../../docs/research/streaming-8x4-lean-timing-20261227.md#compressed-timing-recovery)
for the scope of the test and the dependencies still needed.

## Native job receipts

`pack.py` is host-only. It invokes no CAD, Docker, network, archive executable,
restore operation or image export. It reads an explicitly SHA-pinned selection
of settled native receipts and independent review anchors. It does not scan or
copy the whole dirty checkout, infer a clean Git state, or promote a partial
checkpoint.

The native receipt's `input_sha256` and `artifact_sha256` maps are authoritative.
The collector follows recursively referenced owned receipts and these declared
top-level metadata contracts: `source_sha256`, campaign protected/reference maps,
`staged_sha256`, `files_sha256`, and the overlay's regular-file/symlink maps.
Relative input/source paths use the selection's exact `origin_root`; artifact,
staged and helper-manifest paths use their document directory. Overlay paths use
`overlay_PDK_root`. Origin/helper provenance strings and arbitrary prose paths
are not treated as launch inputs. The three known native inventory filenames
(`inventory.json`, `native-inventory.json`, `source-inventory.json`) over 32 MiB
are copied as opaque blobs. Other JSON above that bound is rejected, so an
unknown document cannot silently conceal dependency maps. Nondependency native
telemetry retains its exact bytes, including duplicate telemetry keys; declared
dependency manifests use strict duplicate-key rejection.
Add any other required evidence explicitly as an anchor; this is a finite
declared-map closure, not a dependency inference engine.

Every selected or discovered owned receipt needs final status, exit code,
completed closeout, complete input/artifact maps, unchanged inputs and absent
ownership. Settled diagnostic failures can be retained, with their actual
failure status unchanged. Producer success, physical scope, DRC/LVS/timing and
scientific qualification remain separate. The pack seals bytes, not tapeout
acceptance.

The selection JSON has this structure. Every root path is absolute and every
root hash is pinned. The candidate checkpoint must be in the receipt closure.

```json
{
  "schema": "pinwheel-evidence-selection-v1",
  "origin_root": "/absolute/original/checkout",
  "receipts": [{"path": "/absolute/job/report.json", "sha256": "64 hex characters"}],
  "anchors": [{"path": "/absolute/independent-review.json", "sha256": "64 hex characters"}],
  "candidate": {"checkpoint": "/absolute/job/after/checkpoint.odb", "checkpoint_sha256": "64 hex characters"},
  "external_runtime": {
    "image_id": "sha256:64 hex characters",
    "observed_local_repo_digest": "captured from actual image inspect, not inferred from image ID",
    "packed": false,
    "remote_availability_proven": false
  }
}
```

Create a fresh selection after the final source/qualification choice. A running
C17 is excluded; its final receipt/artifacts may be selected only when settled.
Keep old selectors, receipts and original absolute paths unchanged. Record the
selection SHA independently, then inspect a size estimate without copying:

```sh
python3 -B tools/pinwheel-evidence-pack/pack.py plan \
  --selection SELECTION.json --selection-sha256 SELECTION_SHA
```

The plan is a stat/expected-map estimate, not fresh recustody. Full collection
checks every origin path against its expected digest, including duplicate
aliases, and writes at most one byte copy per SHA256:

```sh
python3 -B tools/pinwheel-evidence-pack/pack.py collect \
  --selection SELECTION.json --selection-sha256 SELECTION_SHA --out NEW_PACK
```

`NEW_PACK` must not exist. It contains `index.json`, `seal.json` and
`objects/sha256/<digest>`. Objects are regular byte copies, never hardlinks.
Record the emitted **seal SHA256 outside the pack**, then verify offline:

```sh
python3 -B tools/pinwheel-evidence-pack/pack.py verify \
  --pack NEW_PACK --seal-sha256 EXTERNALLY_RECORDED_SEAL_SHA
```

The verifier checks every object, index identity and the complete declared-map
closure without the original worktree. A later failure during collection leaves
a new unsealed directory; it is not overwritten or accepted as a finished pack.

For a lightweight final index/seal without payload copies, append `--index-only`
to `collect`. It still hashes every source path but creates no CAS objects. Its
later verification requires `--origins`; it is not a portable payload archive.
The exact runtime image and its Nix resources remain external in either mode.
An observed local RepoDigest does not prove future registry availability. Keep
the actual image-inspect anchor and native ELF/source/model identities, and
report the absence of an image export explicitly.

Symlinks retain their literal target text, resolved path and target-content
identity. The PDK overlay's directory symlinks are retained as metadata too;
regular target bytes come from its explicit manifest. The tool never creates
symlinks or writes to historical absolute paths. No restore command is provided.
With `--origins`, both file and directory links must still exist as symlinks,
with the same literal target, resolved path and file/directory kind. Offline CAS
verification checks the sealed historical bytes/metadata and does not claim
that current origin links are unchanged.
A later restore must use a fresh isolated directory, reject existing mismatched
paths and preserve original-path identity separately from any new replay
mapping. Expired campaign receipts must not be edited to permit a rerun: a new
authorized policy/window, new outputs and a reviewed relocation are required.

Host regressions use temporary synthetic bytes only:

```sh
python3 -B -m unittest discover -s tools/pinwheel-evidence-pack -v
```

Before closing a managed worktree, use the separate
[whole-build retention utility](WHOLE_BUILD_RETENTION.md) when earlier ignored
experiment outputs also need preservation. The receipt-bound CAS alone is not
an archive of every file under `build/`.
