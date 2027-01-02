# How to review the collective protocol investigation

The [research entry point](collective-protocols.md) is about
what to try on the pins. This page tracks a separate concern,
how to inspect and preserve the work.

## Budget observed at c566769a

The local research history starts at `37b4ef8f` and includes
446 small commits at this checkpoint. A direct Git count gives
**1,353 changed paths**. This exceeds the repository publication
budget of 1,000 paths for one review. Each local staging check
has its own inputs. The range checker also prices all intermediate
versions. Repeated updates to the pre-existing research journal
account for roughly 96 MB of that history, even while raw runs
stay under the ignored build tree.

Keep the branch and original commits intact. Check the full range
with the [unmodified checker](../../scripts/check-artifacts.py).
Also establish whether the following earlier milestones are
individually reviewable. Each row uses the previous endpoint as
its base, starting at `37b4ef8f`. These are local measurements.
A series of passing checks does **not** qualify a larger range
or authorize a push. No external action is planned.

| Through | Milestone |
| --- | --- |
| `21af34db` | First decision on calendars and timed programs |
| `3b4aa9a4` | Ranking, retiming and alignment |
| `c451b053` | Timed feedback, pooling and rank selection |
| `8e55b9d4` | Allocation, certificates and shared teams |
| `104490d7` | Team policies, retries and histogram readout |
| `89287234` | Self timing, public arbitration and the one-batch comparison |
| `c566769a` | Private lookup, commitments, witness prices and score certificates |

Use `python3.12 -B scripts/check-artifacts.py --base BASE --head END`
one at a time against local Git objects. Store JSON and failures under
`build/collective/review-01`. Allow ten minutes total for this
read-only check of both the complete range and the seven parts.
Stop for an unexpected failure or local resource pressure. No
checkout of old commits in the working tree. Account for further
history before closeout.

### First audit

The full range failed both size checks. No
other error. Seven separate ranges passed.
The check took 91.2 seconds including the
whole-history scan. The names below are local
JSON receipts in `build/collective/review-01`.
Rerun with the exact bases and endpoints above
to reconstruct them. Preserve the failed
receipt alongside the others.

| File stem | Endpoint | Commits | Paths | Bytes priced | Result |
| --- | --- | ---: | ---: | ---: | --- |
| changes-00 | Entire range | 446 | 1,353 | 112,590,776 | Over both limits |
| changes-01 | 21af34db | 125 | 249 | 17,481,203 | Pass |
| changes-02 | 3b4aa9a4 | 72 | 233 | 22,467,982 | Pass |
| changes-03 | c451b053 | 37 | 219 | 18,448,614 | Pass |
| changes-04 | 8e55b9d4 | 42 | 186 | 18,363,573 | Pass |
| changes-05 | 104490d7 | 44 | 163 | 15,016,764 | Pass |
| changes-06 | 89287234 | 80 | 227 | 14,195,253 | Pass |
| changes-07 | c566769a | 46 | 141 | 6,617,387 | Pass |

The ranges are consecutive. Earlier versions
of paths shared across milestones explain why
adding the path counts is not meaningful.
The substantial repeated cost comes from the
journal, which predates this project. Group
future journal receipts by decision. Keep the
run details in the technical owners. Do not
remove, rebase or compress prior evidence to
reduce the range count.

## Integration decision, January 2

Close discovery with [the two-wire experiment](collective-two-wires.md).
Keep the entire local development history for **one review**.
No merge or external action. Leave the competition design,
frozen release evidence, historical admission authority and
published site alone. Preserve the three examples and the local
laboratory. Work on the programmer's interface, review structure,
scientific record, reproduction and retention.

At `5a976dba` against the local `main` at `6d0c2b3b`, a first
count of every distinct introduced (path, mode, blob) gives

| Measure | Count |
| --- | ---: |
| Commits in the range | 817 |
| Introduced paths | 2,288 |
| Versions | 4,186 |
| Bytes still present in those versions at the tip | 11,099,243 |
| Sum of the largest version of each path | 11,115,702 |
| Entire versions including revisions | 137,404,023 |
| Of which 183 versions of the research journal | 96,106,628 |

Do not make the last tree the only test. A trace or large data
file can enter history in the middle of an apparently small change.
Do not give a file a free pass because of its name or location.
Try bounded revision accounting for readable text. Charge the first
version in full, then the bytes between the unchanged ends of
successive versions at the same path and mode. The ends cannot
overlap. Even the smallest change still undergoes the full blob
checks. Keep an independent upper bound on the complete history,
the number of versions and the number of paths. Keep original
limits on ordinary material. Exercise the old policy, the new
policy, isolated adversarial fixtures and the actual Git range.
A policy pass grants no permission to publish.

### Plan for checking the result

* Separate everyday imports from the study collection. Preserve the
  reachability check and the whole-library axiom audit. Test all
  declared libraries and run the witness gate separately.
* Start with an application written using the public operations.
  Compare its independent specification, emitted images, contacts,
  schedule, cost and returned result. Keep the original timing
  failures, handoffs, wiring controls and protocol distinctions.
* Use a clean local checkout outside this tree. Keep its source
  identity and the logs. Run the portable gates, Python regressions,
  selected RTL, verified functional gates and the appropriate
  rejection controls. Check the current website independently of
  the unpublished lab. Recheck the common paths against local main.
* Inventory original local material separately from these fresh
  checks. Verify available recovery paths. Record what remains
  unprotected. No cleanup, archival or storage redirection.

Use fresh local attempts in `build/collective`, `build/validation`
and the corresponding standard gate directories. Keep the earlier
comparison caps on replays, including the limit of four simulators.
One main job at a time. Use the repository gates' bounds for full
validation. Allow ten minutes per local publication audit. Keep
the earlier read-only measurements, incomplete runs and first
failures. Check local free space before large runs.
