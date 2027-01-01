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
