# Research workflow

Start at [status](status.md). Research should reduce a named uncertainty and leave
an evidence-backed decision that another person or agent can recover without the
conversation. This workflow applies to interpretation, literature review, Lean
proofs, RTL experiments, and physical validation; it does not launch work or grant
authority beyond the user's approved scope.

For the frozen 8×4 and historical experiments, see the
[recovery instructions](local-evidence/recovery.md) and the October
[curated integration boundary](streaming-8x4-curated-pr-20261026.md).

## Record ownership

| Record | Owns | Update when |
| --- | --- | --- |
| [Status](status.md) | Active question, current belief, next discriminator, scope | A result changes the next decision; rewrite rather than accumulate history |
| [Results](results.md) | Completed conclusions, limitations, reopening conditions | A study reaches an interpretable conclusion |
| [Journal](journal.md) | Dated decisive receipts and interrupted-attempt references | A milestone or attempt needs a durable reconstruction path |
| [Technical studies](../README.md) | Detailed models, experiments, measurements, reproduction | The corresponding implementation or evidence changes |
| This workflow | Durable research rules | Experience demonstrates a rule needs changing |

Current priorities have one owner: status. Old plans describe their historical
context. Results link to detailed studies rather than copying their tables. A
negative result remains useful even if its implementation is never adopted.

## The bounded loop

1. Recover the active question, strongest relevant evidence, baseline, and actual
   checkout state. Read only the technical owners needed for the decision. Check
   for work already in progress before changing shared files or starting a run.
2. Name competing explanations and the smallest useful discriminator. For an
   attribution claim, change one primary factor; a multi-factor search must say so.
3. Before execution, record the comparison, correctness contract, evaluation
   identity, expected cost, resource limits, and stop conditions. Reuse authority
   already granted. An absent budget is unknown, and a new run tag does not reset
   cumulative resource use or authorize external work.
4. Implement and verify within that scope using the existing domain runners. For
   a replacement backend, establish the relevant correspondence before advancing
   to expensive measurements. Record unsuccessful and interrupted attempts
   and keep the observations needed to interpret them.
5. Interpret what the result supports and what remains unresolved. Separate a
   broken tool or invalid comparison from evidence against a hardware hypothesis.
6. Write back the result, evidence location, changed belief, and next allocation.
   [Account for the working material](#artifacts-and-closeout) before closing the task.
   Continue within the approved bounds when there is a useful next question.
   Stop when the scope, budget, or evidence prevents valid continuation.

For interpretation or reading alone, use a short note in the relevant study;
there is no requirement to invent a campaign, trial, or implementation task.
Local edits and commits, remote execution, publication, and changes to defaults
retain their actual task authority. A record describes permission; it cannot issue it.

## Exploration with temporary size overages

User direction on **2026-09-25** permits temporary size/area overages while
exploring architectural ideas, provided they are recorded. An early candidate
may exceed a repair experiment's area allowance or the eventual chip size target.
Size alone should not eliminate an idea before its benefit can be understood;
the first useful implementation may become smaller through later optimization.

For such an experiment, record the idea being tested, the original target and
reference, candidate size, and the absolute and percentage overage. Distinguish
estimates from measurements; mark unknown costs until measured. Record the
observed benefit, other regressions, and possible reductions or the next
optimization question. A complete shrinking plan is not required in advance.
Keep a reproducible baseline and the original acceptance results alongside the
exploratory result. If the floorplan or other comparison conditions change,
record those changes as well.

An oversized candidate can establish a useful architectural result while still
failing final size qualification. Final acceptance retains its applicable size,
behavioral and physical requirements. This standing direction removes size-only
approval stops within the authorized exploratory work; CAD runtime and resource
budgets remain separately recorded. Progress is judged by what the experiment
teaches and whether further development is justified.

## Experiment record

Use this small template in the owning study or a retained run-local brief. Link it
from status rather than keeping another live plan. Existing runner receipts supply
hashes and counts; do not duplicate them by hand unnecessarily.

```text
Study / run identity; date; planned, running, interrupted, or closed:
Question and decision this experiment could change:
Hypothesis, competing explanation, and decisive prior evidence:
Baseline and candidate source identities; intended change:
Fixed semantics, workload/capacity, timing/area boundary, and controls:
Evaluator, toolchain, library/PDK, configuration, and seed identities:
Proof obligations, independent checks, metrics, and acceptance gates:
Approved effects; attempt/time/memory/concurrency limits; cumulative use:
Artifact location, progress/cancel method, and stop conditions:
Observed result and exact receipt identity:
Evidence verdict: supported / unsupported / inconclusive / invalid:
Allocation: continue / revise / defer / retire / await authority:
Limitations, reopening condition, and next discriminator:
Recovery requirement:
Durable source and evidence:
Remaining local-only dependencies or preservation gaps:
Disposition of working material:
```

These are descriptive fields, not a new schema or runner. A semantic proof can
pass while a performance hypothesis fails. A correct candidate can be deferred
because its measured gain does not justify another routing run.

## Evidence standards for hardware

- **Lean:** name the theorem, modeled inputs/states, invariants, and axiom audit.
  Exact pin/capture edges and atomic loading remain part of the current contract.
- **RTL simulation:** name the independent oracle, coverage, defined-bit boundary,
  and detected mutations. Finite regression is not universal translation proof.
- **Mapping:** record full-core scope and constraints. Cell sums and ABC estimates
  do not establish routed area or clock frequency.
- **Physical validation:** identify final netlist, parasitics, libraries/corners,
  SDC, floorplan, and flow settings. Compare fresh extracted setup/hold, electrical
  limits, layout checks, and implemented-netlist behavior. Partial states may
  inherit stale metrics; distinguish them from final extracted evidence.

Keep baseline and candidate comparable. Do not hide a timing failure by changing
clock/I/O constraints, declaring an unproved false path, narrowing accepted
programs, or inserting protocol cycles. A deliberate contract change is a new
comparison. Corrections to the evaluator or constraints require a new identity
and reconsideration of affected results, not relabeling the old measurements.

## Outside research

Record the question, primary source and revision/access date when known, relevant
idea, assumptions, applicability, and adoption decision in the owning study. Name
what we implemented versus what merely inspired it, and what evidence could
justify further work. The [timed-component sources](../engine/timed-components.md#sources-and-next-application)
and [storage primitive review](../storage-primitives.md) are existing examples.
Do not fabricate missing historical access dates or imply that a source was
rechecked online during a documentation consolidation.

## Artifacts and closeout

Design for a fresh clone. Record the conclusion in its owning study and keep
the smallest set of inputs and observations that lets someone recover the
work to the standard the claim requires. Use the [experiment record](#experiment-record)
and existing receipts. Routine development needs no separate inventory.

### Decide what must survive

| Class | What to keep | Default lifetime |
| --- | --- | --- |
| Durable source and knowledge | Definitions, proofs, executable specifications, hardware, generators, tests, procedures and conclusions in Git | Project lifetime |
| Essential evidence | Selected measurements, witnesses, receipts or exact hardware views in independently recoverable storage | While a claim, comparison, release or continuation depends on them |
| Reconstructible dependencies | Pin versions, acquisition instructions and integrity checks in Git. Reuse verified installations | Cache while useful |
| Working material | Isolated build products, temporary checkouts, intermediate calculations and routine logs | Review at task closeout and retire when authorized |

Classify by use. A generated netlist may be routine output in one experiment
and the exact input to a release in another. Protect unique source even when
found under an ignored directory. If a dependency cannot be obtained again,
record that gap and protect the available copy.

### Choose the recovery requirement

Start with **recomputation**. Keep the source revision, procedure, configuration,
tool and input identities, and the check that establishes an equivalent result.
For example, a theorem can be checked again from Lean source and its pinned
toolchain. Ordinary compiled modules can be regenerated.

Add either or both of the following when the claim needs them.

- **Historical recovery** requires the original bytes. Record their digest
  and retrieval location, then recover and verify them without the original
  workspace. Preserve the exact frozen GDS even if a generator is available.
- **Independent validation** requires enough original inputs, observations
  and checking instructions to reassess the claim. For a timing margin this
  may include the matching netlist, parasitics, libraries, constraints, corner
  pairings and raw reports. A summary of slack alone is insufficient.

For unsuccessful work, record the hypothesis, baseline, intervention,
decisive observation and reopening condition. Retain a minimal counterexample
with its inputs when one exists. Distinguish a falsified hypothesis from an
invalid comparison, tool failure or interrupted run. Keep retries distinct.
Preserve a checkpoint if a planned continuation needs it.

### Close the task

1. Link the conclusion to its source and selected evidence. Identify any
   dependencies another person would need outside Git. Keep historical
   receipts and producer identities intact when locations change.
2. Verify the required recovery. A digest identifies missing bytes but cannot
   restore them. An [index-only evidence pack](../../tools/pinwheel-evidence-pack/README.md)
   still depends on its origins. A second copy on the same machine protects
   against worktree loss but leaves machine loss unresolved. Record gaps
   explicitly and give any new run a fresh identity.
3. [Inspect the workspace](../development.md#workspace-lifecycle). Identify
   what remains active, what needs protection and why, and what is eligible
   for retirement. If ownership or recoverability is unclear, hold the
   affected material and name the check that would resolve the uncertainty.
4. Consider an item eligible only when its purpose is known, it is idle,
   unique work is accounted for, required recovery has been demonstrated,
   and no research reference, dependent run or retention obligation still
   needs that copy. Eligibility grants no permission to delete, archive or
   publish. Report outstanding work when authority or evidence is missing.

Use [whole-build retention](../../tools/pinwheel-evidence-pack/WHOLE_BUILD_RETENTION.md)
only as an exceptional safeguard when a valuable workspace is at risk and
selection cannot be completed in time. Record what remains to be reviewed.

### Publish selectively

Keep new raw outputs under `build/<owner>/<attempt>/`. Publish concise
conclusions and selected compact manifests such as [fetch-results.json](../../physical/experiments/fetch-results.json)
separately. Do not recursively copy a run into documentation or force-add
ignored output. Run historical exporters on their preserved source branch
with their original baseline contracts. Never edit an old certificate to fit
a new storage layout.

Before committing, stage the intended files and check the actual Git index.
Before a PR, check all the introduced versions with the same command.

```sh
python3 -B scripts/check-artifacts.py
python3 -B scripts/check-artifacts.py --base origin/main --head HEAD
```

The [guard](../../scripts/check-artifacts.py) reads only local Git objects.
It installs no hooks and changes no Git configuration. The workflow selects
exact base and head commits with full history. A missing comparison object
fails the check. The policy comes from the selected index or head tree,
so an unstaged edit cannot change it. Compare every distinct introduced
**path, mode and blob**, including merge resolutions, copied paths and
versions removed before the tip. Exclude a version already present at the
same path and mode in the exact base.

[Policy 2](../../tools/artifact-policy.json) separates two questions.

| What is bounded? | Limit |
| --- | ---: |
| An ordinary blob, in any revision | 1 MiB |
| Material introduced across the whole review | 25 MiB |
| Ordinary paths, including data, fixtures and generated text | 1,000 |
| All paths, including source | 4,096 |
| Distinct path, mode and blob versions | 16,384 |
| Full bytes of non-exempt versions before sharing | 256 MiB |

**How much did we introduce?** Each non-exempt file pays in full on first appearance.
Ordinary files pay in full on each revision. For readable Lean, Python and
Markdown (`.lean`, `.py`, `.md`), a later version at the same path and mode
may reuse its predecessor's identical prefix and suffix. Charge everything
between them, including unchanged material between distant edits. The two
ends cannot overlap. Use first occurrences in Git's reverse topological
order. A moved file pays again. Deleting a file never refunds bytes.

**What must we inspect?** Always the entire version. Build, cache, compiled
and raw execution paths still fail. The guard also rejects pin dumps,
binary signatures, invalid UTF-8 and binary control bytes. Directories
named `fixtures`, `generated`, `vendor`, `evidence` or `local-evidence`,
explicit generation notices at the start and lines over 4,096 bytes
disqualify a file from revision sharing. Humans still review authorship
and relevance. A text heuristic cannot identify every generated report.

Exact path, mode, SHA-256 and size exceptions preserve specific historical
fixtures and illustrations. The [index](local-evidence/payload-index.jsonl)
allows at most 4 MiB and 16,000 strict five-field rows. It cannot embed
reports. A first policy review may use `--bootstrap-policy` with the exact
`--bootstrap-policy-sha256` only before a policy exists in the selected tree.
Policy and checker changes require source review. A pass establishes
these bounds only. It grants no publication authority or chip qualification.

Use fresh run tags where runners support them. Some older runners overwrite their
success receipt; inspect that behavior before rerunning and preserve any evidence
needed for an existing comparison in an approved separate location first. Keep
failed attempts and retries distinct. Record measured resource use when available;
otherwise label it unrecorded. Historical commit dates are not experiment timestamps.

At closeout update the technical study, results, a concise journal receipt, and
status as applicable. Change this workflow only for a durable lesson. For docs-only
work, check relative links, source/commit references, contradictory status, and
`git diff --check`; avoid rerunning physical or proof suites solely for prose edits.
