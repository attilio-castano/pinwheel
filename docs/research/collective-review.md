# How to review the collective protocol investigation

Start with [a wait and two samples](../programmability/flow.md).
Then try [a second reservation](../programmability/README.md#write-a-fourth-program).
The shortest route through the science goes from the two calls of
`first_free` in that program to [a wiring mistake](collective-two-wires.md)
on a board of seven chips. The mistake preserves a ballot but breaks a
table lookup, even when the two programs implement the same Boolean
function. **The representation of an answer determines what you can
connect to it.**

## One branch, one review

Review `codex/collective-protocols` as a whole against `main`.
The [closeout](collective-closeout.md) gives the proposed change,
clean verification record and [recovery plan](collective-closeout.md#evidence-custody).
The earlier measurements below explain why the original publication
check failed. Preserve the individual commits. The date-ordered
[research journal](journal.md) records the search, including abandoned
approaches. The [guide to results](results.md#shared-wires-as-programs)
summarizes what survived.

1. **Read a program.** Watch a second device read the sensor clock
   using [the same three operations](../programmability/flow.md#connect-a-second-program).
   Check the [firmware comparison](../../test/test_collective_firmware.py).
   Follow [second_spare.py](../../examples/second_spare.py)
   through [the public operations](../../scripts/collective/dates.py) and
   [the tests](../../test/test_collective_dates.py). Look for any place
   the host might have computed the two answers. Try an out-of-range
   delay. Then try [the six-job program](collective-quiet.md#one-program-three-layouts).
2. **Check the mathematics.** Start at [the small Lean root](../../Pinwheel/Collective.lean).
   The [gate](../../Pinwheel/Collective/FlowDateMex.lean), its
   [causal restriction](../../Pinwheel/Collective/FlowDateTerm.lean),
   [converse](../../Pinwheel/Collective/FlowDateMask.lean) and
   [delay test](../../Pinwheel/Collective/FlowDateWait.lean) concern
   abstract dates. [Pulses](../../Pinwheel/Collective/FlowDateWire.lean)
   require actual clock inequalities. Follow the [wait and pulse
   implementation](collective-dates.md#one-ordinary-guard-becomes-a-date-gate)
   for the step between those models.
3. **Try to break the implementation.** Inspect [the checker for
   connected circuits](../../Pinwheel/Collective/ReplayCircuit.lean),
   [the serial replay](../../scripts/CollectiveBank.lean) and
   [the network testbench](../../scripts/collective/parallel.py).
   Check why both the late probe and the disconnected trigger can
   return plausible bits. A pass on a negative example means the
   predicted failure was actually observed.
4. **Change the fault model.** Read [the seven-voter argument](collective-showcase.md#a-decision-in-two-words)
   beside [a split vote](collective-echo.md) and
   [the retained-state obstruction](collective-record.md#the-obstruction-on-readystep).
   Then read [the same-board proof](../../Pinwheel/Collective/SingleBusBridge.lean).
   A clock error that invalidates the table still gives a valid
   outcome for a split ballot. The table has no faulty-driver guarantee.
5. **Review integration separately.** Compare [the library roots](../development.md)
   and the [witness audit](../../scripts/check-witness.py).
   Check the [publication policy](#publication-guard) and controls against
   the entire range, then the [recovery check](#recovery-check).
   The competition design and release candidate have separate owners.

The [source language comparison](collective-interfaces.md) tests the
same timing operations against individual peripherals and connected
programs, using the old firmware as a reference.

## Where the code lives

| Layer | Use this first | Contract |
| --- | --- | --- |
| Local source | [Scripts](../../scripts/collective/contacts.py), [calendar and execution](../../scripts/collective/calendar.py), [peripheral recipes](../../scripts/collective/protocols.py) | One counted operation, fixed spans and waits. Preserve the words and account for service. |
| Shared conductors | [Named sites](../../scripts/collective/fabric.py), [one wire](../../examples/spread.py), [connected replay](../../Pinwheel/Collective/ReplayFlow.lean) | Under simultaneous launch each site can evaluate the others' actual drives. The inputs must be realizable with passive wiring. |
| Date language | [Date expressions](../../scripts/collective/flow_dates.py), [table synthesis](../../scripts/collective/flow_date_table.py) | A name with a bound, a constant or a first vacancy. No runtime input needed to construct the expression. |
| Placement and time | [Schedule](../../scripts/collective/flow_date_clock.py), [pulse rows](../../scripts/collective/flow_date_emit.py) | Assign output pads and clock offsets. Reject unsafe ranges, charge copies and idle time. |
| Lowering | [Compiler](../../scripts/collective/flow_date_install.py), [existing assembler](../../scripts/streaming_ready_compile.py) | Emit immutable images first. Bind the local counts on each launch. Only the research adapter may inject an out-of-contract delay. |
| Shared runtime | [Quad frames](../../scripts/collective/slots.py), [network](../../scripts/collective/bank.py), [local bench](../../scripts/collective/bench.py) | Price all ports, resolve each tap at the pre-edge, retain receipts. Verification may read all pins after the run. |
| Other representations | [Flow slots](../../scripts/collective/flow.py), [repair](../../scripts/collective/flow_layout.py), [lookup](../../scripts/collective/fold.py), [ballot](../../scripts/collective/seven.py) | A particular fragment may support a more economical implementation. Match the fragment and test the exceptional cases. |
| Full study | [Research imports by topic](../../PinwheelCollective.lean), [witnesses](../../PinwheelWitness.lean), [experiment catalog](../../scripts/check-collective.py) | Earlier constructions, lower bounds and individual controls remain available for checking. Their assumptions stay local. |

### When does one interaction drive the next?

A chip can drive or release, wait for a pin predicate, sample and
advance. It can also run out of credit. A pull-up computes a meet
of release bits at a single instant. The **first time** a wire
is released depends on an entire prefix. A guard can emit a
fresh pulse at a fixed offset from that event. This is the link
that makes a vacancy usable as another reservation.

* **Observable**. A value can be read at the end. A host can often
  infer more from the finish times than the next program can use.
  A local timeout is a particularly strong example.
* **Available**. A continuation can distinguish enough histories
  to compute the requested function. On a direct Flow register the
  exact test is whether equal remaining registers always demand
  equal answers. [The adapter theorem](collective-language.md#the-price-of-an-adapter)
  gives a finite construction, potentially exponential in the width.
* **Directly usable**. The state already has the promised encoding
  at the promised time. [Stage.zero and Stage.thenDo](../../Pinwheel/Collective/FlowStage.lean)
  specify free conversion and composition. Lengths add, and bills
  use the actual intermediate state. A value that is available in
  principle may be too late for a particular consumer.

For dates, a sharper test works. Whenever two inputs require different
outputs, some input must distinguish them by the earlier output date.
For bounded outputs this condition suffices. Delaying all replies
until the worst deficit disappears gives the minimum uniform shift.
This concerns causal information. It gives no minimum chip count or
limit on propagation delay. It also does not turn the transient low
at two **different** times into two independent fault domains.

### What does the interaction save?

| Implementation of the same repair question | Devices | Signal nets | Words | TX bits | Quad commands | Active port clocks | Elapsed clocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Separate stages | 63 | 28 | 144 | 1,675 | 379 | 92,993 | 2,690 slow |
| Public directory and question | 48 | 21 | 109 | 1,186 | 289 | 70,913 | 2,467 slow |
| Simultaneous launch | 22 | 10 | 91 | 0 | 159 | 38,961 | 2,792 common |

All three include boot through release and one RX bit. They use one
concurrent host port per chip, plus clocks and reset. The
[first two](collective-return.md) use a 2:1 clock ratio and scheduled
service. The second can combine information known at compile time.
The [third](collective-quiet.md#what-changed-when-the-wait-became-bounded)
puts the directory and question into the installed programs and
needs no service during the computation. It spends more elapsed
clock periods. These units have no measured duration on a board.

For a host holding all the inputs, a short local calculation is the
obvious baseline. The reason to involve the wires is a distributed
input or a need for the participants to act on the answer. A more
direct communication comparison is [arbitration](collective-arbitration.md#both-digital-replays-agree).
Its 4,055 clocks beat a [4,592-position bound](collective-rounds.md#4592-is-certified)
on fixed simultaneous binary OR encodings for that family. Count
the 1,541 devices and concurrent ports too. This is a saving in
public positions under that comparison, with substantial local
equipment.

### Other routes through the mathematics

* [Passive pooling](collective-lattices.md) asks when a single
  Boolean question distinguishes every state after suitable future
  meets. [Phase schedules](collective-tableaux.md) price a different
  algebra, the increasing maps obtained by rounding up.
* [The launch date as another digit](collective-phase-offers.md)
  shows why an apparent capacity gain can spend a timing assumption.
  [Self-feedback](collective-switches.md#exact-action-on-a-periodic-timeline)
  permits even non-monotone transformations on positive phases.
* [Preferred certificates](collective-preferences.md) use one
  return path to select among several equally good explanations of
  an allocation. [The original study](collective-protocols.md) links
  the broader sequence of experiments and the PIO and PRU comparison.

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
with the checker at `c566769a` under the policy at that revision.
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

### Publication guard

Adopt [bounded revision accounting](README.md#publish-selectively) in
`aec82bbf`. The cost of a new file still starts at its full size.
The hard limits on whole versions apply before any sharing.
The [tests](../../test/test_artifact_policy.py) include files later
removed from a large change, aliases, merges, binary inputs and exact
historical exceptions. Review [the checker](../../scripts/check-artifacts.py)
and [the data](../../tools/artifact-policy.json) together. There is no
exception for this investigation. A path ending in `.lean` can still be
generated, and meaningful review still requires reading the material.

Local comparisons against `6d0c2b3b`, under `build/collective/`

| Attempt | Evidence |
| --- | --- |
| `review-policy-02` and `04` | Per-object and batched Git reads produced the same three reports. Both reproduce the original rejection at `c566769a` against `37b4ef8f`. At `5a976dba` policy 1 rejects the path and byte totals. A provisional policy 2 prices the same 4,186 versions at 14,596,041 bytes. |
| `review-policy-05` | 36 isolated tests pass, including intermediate binary and oversized files in the larger range. |
| `review-policy-06/range.json` | The committed guard and policy at `aec82bbf` pass 819 commits, 2,292 paths, 4,192 versions, 137,523,211 full bytes, 14,700,185 charged bytes. Seven ordinary paths. No exceptions used. |
| `review-policy-07` | All 18 historical clean-source controls pass. These run with `PINWHEEL_RUN_HISTORICAL_TESTS=1`. The pinned release manifest and its old policy retain their original meaning. |

Rerun the full range at the actual review tip. Historical comparisons
do not cover later commits.

### A test for the interface

Use two busy channels from 0 through 3. Announce the first free
channel, feed it back as a reservation and ask whether channel 3
is the next spare. The reference sorts all unused channels and
takes the second. Change one START operand by one logical bit.
Check for equal images, timing, contacts consistent with the changed
data and no host activity from the end of START to readout.
Keep a deliberately late result. Try at least one other expression
with the same interface. The application should need no custom
simulator, packet decoder or timing model.

Use all 16 inputs at the nominal and longest supported delays for
connected tests. Use the raw clock interpreter for all independent
0–1 delays. Allow up to one million device clocks per replay, with
fresh `review-date-*` attempts. Try a local proof for an edited
program using the [causal replay rule](../../Pinwheel/Collective/ReplayCircuit.lean).
The criterion for keeping it is whether the programmer can check
the actual programs, local inputs and wires, including a disagreement
that would be invisible in the final bit. Limit each proof check to
the existing one-thread, ten-minute budget. Keep failures and their
diagnostics. The gate-level input and the serial upload remain
separate checks.

Use `review-lean-*` and `review-witness-*` for the library split and
audit checks. The default build should match the original root.
Require the standalone first-free calculus to use only `Init`.
In the witness gate, test the private declaration name produced by
a module under `PinwheelWitness`, separately from the ordinary
`Pinwheel` control. Use `review-board-*` to bring two complete
powered sessions to the existing command line. Keep its assumptions
and limits in [the board study](collective-two-wires.md).

### What changed in the proof boundary

The small calculus has one producer for a private or constant date
and one way to combine announcements. A probe asks an equality
question. The compiler accepts a table through the same interface.
The [second spare](../programmability/README.md#write-a-fourth-program)
uses just this part of the system. Installed streaming programs,
time windows, local decisions and the host schedule still matter.
For example, interpreting an arbitrary program's completion flag
as a new date would evade the [retention limit](collective-record.md).
Keep the different representations and their conversion obligations
explicit.

* `review-lean-01..08` isolated the `Init` calculus and exposed missing
  dependencies on the way back to the larger repair proof. The first
  combined import in `09` failed. The declaration survey in `10` and
  the failing `SerialFrame` import in `11` led to distinct names for
  the SNI image and trace, `Colors.boundaryCost` and `Catalan.FrameComplete`.
  `12` built both roots. [The import tests](../../test/test_collective_roots.py)
  require the default chip and hardware libraries to stay independent
  of the research graph.
* `review-lean-13..14` checked the gate split. Private declarations
  have the module name in their kernel name. The previous filter
  could miss an unused private witness axiom. `build/witness/review-witness-01`
  built 26 witness files plus the root, audited 66,621 declarations
  including 39,215 theorems in the loaded environment, and rejected
  `_private.PinwheelWitness.PrivateControl.0.forbiddenUnused`.
  The historical `test/ProofAudit.lean` stays intact. The gate extends
  its imports and owner list for each check.
* `review-date-01..03` tried an edited program. A local process
  measurement in `02` was denied. `04` and `05` agree on 36 executable
  Lean and RTL sessions, 513,700 chip clocks, trace digest
  `efbd1b61afbb28dc1fe028543829291ed29f5c28234cd8ebf733c2dca036a07d`.
  `05` also checked the installed executions in the kernel. It took
  93.834 seconds for the quoted proofs and 134.205 seconds overall.
  This comparison covers 16 pairs twice, the last safe wire and its
  first collision, and the shifted table. A separate raw clock test
  varies all six delays independently on each pair.
* The [proof generator](../../scripts/collective/demo_dates.py)
  uses words, START counts, tap lists and traces from the run.
  [ReplayDates](../../Pinwheel/Collective/ReplayDates.lean) checks
  these against the device model and the date equations. When two
  receivers use the same original source chips and one adds the
  other's announcement, `Checked.reserve` proves they are the first
  and second missing dates. It does not infer identity between two
  physical copies from the fact that both reported the same date.
  [Control cases](../../scripts/check-dates.py) change a word, count,
  sampled level, drive, delay, date, stop time, answer and horizon.
  The collision has a certified execution **and a failed date
  specification**. The [shared board](collective-two-wires.md#reproduce-an-edited-address)
  has a different boundary for warm transfers.

### Recovery check

Take a local, index-only inventory of the idle `build/collective`
tree. Keep the index in a new sibling directory. Count every attempt
including empty or interrupted ones. Hash twice and require the same
file identities, timestamps, modes and contents. Allow twenty minutes
per inventory, 200,000 entries and 200 MiB of local metadata for the
current tree. Use an independent SHA-256 pin to verify selected runs
by relative name. Test missing and changed files, wrong pins, incomplete
restores and a moved tree on **tiny synthetic inputs** first. Use
the [existing inventory code](../../tools/pinwheel-evidence-pack/retain_build.py).
No archiving, removal or modification of the original evidence.
Keep the recorded identity of the primary checkout separate from that
of a new reproduction. A successful rehash on the source volume leaves
independent retrieval open.

### Clean verification boundary

Use an independent, single-branch Git clone from the local repository
outside the source tree. Require an empty status, no alternates, full
reachable history and no inherited `build` or `.lake`. Run the
[portable host suites](../validation.md#portable-physical-tool-host-regressions)
first with their fresh-checkout guards. Use the pinned toolchain. Check
the standard [pre-push tests](../validation.md#local-pre-push-checks),
the witness gate, publication and historical controls, portable release
checks and regenerated release RTL with simulation. Allow the release
runner's three hours per full proof gate. Keep one main run at a time,
up to three Lean threads for the foundation build and one for witnesses
and local proofs. The optional serial mode caps an individual file at
900 seconds. A single-thread development build here took 1,335 seconds
for the pre-existing `StreamingEthernetRefill` file alone.

For integration use the [local December 29 release ZIP](journal.md#2026-12-29--guard-03-rehearsal)
and [two models](collective-showcase.md#direct-digital-check).
`review-inputs-01` verified the pinned ZIP, rehearsal report, private
CDL, individual GDS, LEF and Verilog and both model digests. Recover
the three views with the [existing helper](../submission.md#guard-03)
into a fresh local directory. Compare their hashes again. Use the
recovered Verilog for connected tests. Keep original guard-03 receipts
and timing inputs untouched. Give the new checks their own identities.

* Start cold on the programmer's path. Try each act and change a live
  input. Recheck first-free through `check-dates.py` and the shared
  board through `check-seven.py --board`. Each stays below one million
  chip clocks per backend with at most four simulators and ten minutes
  per connected backend. Preserve a timing failure and a wiring failure.
  Compare the existing autonomous repair, seven-voter and single-chip
  checks with their original settings and budgets. Check the edited
  claims and their failure controls independently.
* Check recordings and rebuild [the existing site](../explorer/README.md#validate-or-rebuild-the-retained-snapshot)
  locally. Exercise the site and lab separately using the repository's
  offline browser tests. No hosted workflow, publication, layout,
  timing signoff, release packaging or submission.
* Keep the clone and its logs available through review. Record
  attempts on the exact tested commit. If only documentation or
  receipts change later, check those changes, the remaining range
  and that the executable inputs are still identical.

### Reproduce the central comparisons

Use the [local prerequisites](../programmability/README.md) and
one clean checkout. Start with the cold tour. Each tag below names
a **new** directory under `build/collective/`. Run the commands in
order and change the tags on a second pass.

```sh
python3.12 -B scripts/demo-programs.py --tag tour --prove
python3.12 -B scripts/demo-programs.py --tag address --board 001000 --prove
PYTHONPATH=scripts python3.12 -B examples/spread.py 0 1 0 --width 1 --prove
python3.12 -B scripts/check-flow.py --tag local --prove
python3.12 -B scripts/check-dates.py --tag dates --prove
python3.12 -B scripts/check-seven.py --tag votes
python3.12 -B scripts/check-seven.py --tag board --board
```

The first two commands check the claims named in the generated
`Check.lean` files. Compare the status **and** returned data in
`address/passed.json`. The next three include connected execution
checks for scripts, directed pulses and the timing controls.
Compare the `phase-0` and `phase-1` entries in `local/sessions.json`.
The same sample times give different bits.
In `dates/Check.lean` inspect the proof that `copied` satisfies
`Wired` but has no passive realization.

The last two commands run the network testbench.
Read `votes/rtl/cover.json` separately from the shorted trials in
`votes/shorted/short/results.json`. Compare `board/rtl/shared/8` with
`board/rtl/lost/8`. The stimulus is identical.

For the functional gate pass use fresh tags and append both
`--netlist "$NETLIST" --models "$MODELS"` to the last **four** commands.
Use the recovered guard-03 Verilog and the directory containing
the [two pinned models](collective-showcase.md#direct-digital-check).
The evidence for the [eight representatives](collective-showcase.md#seven-device-comparison)
covers the local histories of all 1,024 elections. Only those eight
elections execute on the gates. The shorted controls execute on RTL.

### Reproduce the representative gate pass

Use the `tour` directory from the [first command](#reproduce-the-central-comparisons)
and the same compiler and simulator. Set `NETLIST` and `MODELS`
as above. The [release demo](../../scripts/demo-entry.py) checks
the succession of four personalities and the sensor. For the two
network examples pass the gate files to the same functions as the
tour. Compare the observed rows, complete stimuli and pins and
the generated testbenches. Include all three repair and six ballot
cases in the tour, including deliberate failures. Give each act a
separate run and fresh output directory. Keep both receipts. On
this host the combined network run exceeded ten minutes.

```sh
(
set -e
python3.12 -B scripts/demo-entry.py --sensor --design guard-03 \
  --netlist "$NETLIST" --models "$MODELS" --out build/entry-demo/speak-01
cmp build/collective/tour/speak.bin build/entry-demo/speak-01/rtl.bin
cmp build/collective/tour/speak.bin build/entry-demo/speak-01/gates.bin
for act in quiet vote
do
PYTHONPATH=scripts python3.12 -B - "$NETLIST" "$MODELS" build/collective/tour "representative-$act-01" "$act" <<'COMPARE'
import json, runpy, sys, time
from pathlib import Path
from types import SimpleNamespace

from collective.demo_checks import Checks
from collective.showcase import ballots
from collective.toolchain import fresh, save, setup, unchanged

netlist, models, tour, tag, act = sys.argv[1:]
ref = Path(tour)
receipt = json.loads((ref / "passed.json").read_text())
demo = runpy.run_path("scripts/demo-programs.py")
out = fresh(tag)
netlist, models = Path(netlist), Path(models)
start, files, compiler, vvp, info = setup(out, netlist, models)
before = receipt["provenance"]
assert __debug__ and receipt["lean"]["checked"] is True
assert not info["changes"] and not info["board_exercised"] and info["gate_design"]
assert info["head"] == before["head"] and info["tools"] == before["tools"]
assert before["files"] == {str(k): v for k, v in files["rtl"].items()}
tools = compiler, vvp, files["gates"]
checks = Checks()
opts = SimpleNamespace(repair=None, quiet_grid=False)
if act == "quiet":
    rows = demo["autonomous"](out, tools, opts, checks)
    expected = (3, 184272)
else:
    assert act == "vote"
    rows = demo["survive"](out, tools, ballots(), checks)
    expected = (6, 83118)

save(out / f"{act}.json", rows)
assert json.loads((out / f"{act}.json").read_bytes()) == receipt[act]
for folder in (f"{act}-0", f"{act}-1"):
    for file in ("network.sv", "replay/stimulus.hex", "replay/pins.hex"):
        actual = (out / folder / file).read_bytes()
        assert actual == (ref / folder / file).read_bytes(), (folder, file)
edges = sum((r["cost"] if act == "quiet" else r)["edges"] for r in rows)
assert (len(rows), edges) == expected
unchanged(netlist, models, files, info)
results = {act: dict(cases=len(rows), edges=edges, traces=[r["trace"] for r in rows])}
save(out / "passed.json", dict(rtl=str(ref), provenance=info, results=results,
                               elapsed_seconds=round(time.monotonic()-start, 3)))
print("PASS", act, len(rows), edges, "chip edges")
COMPARE
done
)
```

The two comparisons answer different questions. The Lean checks
in `tour` use the uploaded instructions and stated timing
assumptions. The gate runs test a finite collection of inputs on
the verified logical netlist. Neither tests a physical board.

### A wiring check before simulation

The compiler lists taps **per listener**. A simulator can resolve
`{A}` at one input and `{A,B}` at another while using the very same
output pad A. Joining those conductors passively makes both listeners
hear B. Check the topology before quoting a wire count. For a fixed
set of independent outputs, prove a criterion for realizing every
listed connection exactly. Treat an input with no contributors as
a constant high. Price nonempty signal nets separately from clocks,
reset, biasing and host connections. Keep tap delays, drive safety
and physical loading as separate obligations.

Exercise the criterion on the dates, repair, table and ballot. Compare
against the earlier counts. Retain the existing crossed-driver control
with its actual interpretation. Test what a literal passive short does
to unanimous no and to a split. Allow two additional seven-chip RTL
runs per comparison, using the same replay limits. Use fresh
`review-wiring-*` attempts. Require the public authoring path to work
without importing a single simulator or peer fixture. A small program
compiled at `7b04c69f` still imported 31 project modules including
`streaming_rtl` and the UART peer corpus.

[`Netlist.passive_iff`](../../Pinwheel/Collective/PassiveNets.lean)
gives an exact answer. **Driver sets are disjoint or equal.** If
two inputs share a driver the conductor is already determined, so
every driver of either must reach both. Conversely use each input's
driver set as its conductor name. Give each driver the set consisting
of itself and all pads listed alongside it anywhere. The condition
makes every required connection and excludes every other one.
`Realizes.same` fixes the partition of driven inputs uniquely.
Unused outputs are irrelevant. Undriven inputs can be tied high.
No inference about capacitive load, pull-up size or delays follows.

The [compiler and simulator](../../scripts/collective/slots.py) group
taps by output **pad**, dropping order and delay for this test only.
Multiple paths from the same pad to one input are rejected separately.
[The test](../../test/test_collective_wiring.py) enumerates the 4,096
incidence matrices with three outputs and four listeners. Independently
assigning net numbers to pads agrees on exactly 466 possibilities, with
1, 105, 300 and 60 cases using zero through three driven nets. The
compiler and assembler path now imports 13 project modules. A test
removes access to the simulators and peer corpus.

| Lowering | Devices | Driven nets | Driving pads | Connected input pads |
| --- | ---: | ---: | ---: | ---: |
| Second spare | 5 | 3 | 6 | 3 |
| One-wire table | 7 | 1 | 6 | 7 |
| Ballot or shared board | 7 | 2 | 7 | 14 |
| Separate repair stages | 63 | 28 | 78 | 76 |
| Public directory and question | 48 | 21 | 59 | 58 |
| Simultaneous repair | 22 | 10 | 30 | 17 |

All previous counts stand. `Layout.conductors` checks either input
order at any of the seven receivers. Only output zero reaches a bank.
The timing summary in the date proof also requires passive wiring.

**Matching every pin can still be insufficient.** On input (2,0),
replace output 1 of chip 0 on the second search by a ten-tick delayed
copy of its output 0. Lean checks `Isolated` and `Wired` again and
proves that no passive wiring realizes these drivers. The two input
lists intersect at a pad but disagree on its companions. This edit
also violates the placement rule. In a separate control the same tap
list repeated twice still gives a passive relation and the same pin
levels. The one-path rule rejects it.

Shorting both voting lines gives one real conductor. In the first
trial voter 1 sinks and all six honest voters say no. In the second
voter 1 releases and only voter 4 says yes. Both trials give no with
the two lines separate. Both give six honest yeses with the short.
The [historical copy](collective-showcase.md#pilot-results) of the
fault alone could not carry voter 4's low to the other side.
[The runner](../../scripts/check-seven.py) reports the two extra
RTL controls apart from the 1,024 normal cases and the eight
functional gate comparisons.

Local `review-wiring-*` attempts in `build/collective/`

| Attempts | Result |
| --- | --- |
| `01..02` | Independent wiring enumeration and six argument orders. Omitting a parent removes the reservation claim. |
| `03` | Built the combined research library and rechecked `review-date-05` and `review-board-01` with the stronger definitions. |
| `04` | 714 collective tests passed. |
| `05` | Two shorted trials, 24,108 chip clocks in RTL. |
| `06` | `bench-1798901598140380000` ran `first_free(b, a, primary)` with one tick on all taps. RX 0. The kernel checked `FirstTwo`. |
| `07` | Checked both new controls with the original `radio-0-20` observations under a 2,048 MiB Lean limit. A 1,024 MiB draft hit the kernel memory limit on `Isolated`. |
