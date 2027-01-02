# Can the first silence issue an instruction?

A continuation of [priority choices](collective-priority.md)
at `6dbc4629`. Suppose a test fixture can serve
one bank at a time. Pick the first bank requesting
service. In each of its lanes keep the first pending
job. The winners have to agree on a date. Each has
its own list of objections. Try to **run a program
selected by the first date no winner objects to**.
No winner list collected by a host. No read between
stages. Include an arbitrary fallback for failure.

## A conjecture with one extra site

The [language](collective-language.md) has two
places to wait. Represent a direct bit by ready
or A-held. Give an extra site the following
instructions, all written in advance.

1. Start ready. It can issue the seed pulse and
   optional screening votes. Stay ready during
   the winner selection. Offer and listen at B
   once to enter a B hold.
2. At each date, keep A. Keep B **only** if
   the date is disabled. Otherwise the winners
   who object to that date will themselves
   renew B. With no objections and no marker,
   the extra site wakes.
3. Give the extra site the same order throughout
   this scan. Offer A when ready and listen to A.
   A single A vote should occur, one slot **after**
   the first allowed and unopposed date. It puts
   the extra site on A hold for the rest of the
   scan. The next date can be contested in this
   very slot.
4. A listener wanting to retire on choice j
   listens to A one slot after j. Fresh listeners
   can thus receive an arbitrary direct register.
   Existing sites can filter their grants. Use a
   forced open, unopposed date after the list for
   the fallback and leave room for its echo.

The first sketch put objections at A and the echo
at B. Reversing them keeps every slot ordered and
allows the same ready/A interface throughout.
Compare the models. Can a helper with only two
distinguishable states at a boundary arrange the
same single pulse for an arbitrary input stream?

## Comparison before execution

Keep the [one-site cost and timing contract](collective-language.md#comparison-contract).
Use Lean and the existing raw and source models.
Inspect every vote, the winning and resulting sets,
the pulse date and both private charges. Include
consecutive openings, vetoes immediately after
a success, missing dates, no requesters, disabled
dates, single-bit changes, a no-echo control and
timing errors. Give the final mask to another
program. Check the public and local TX strings
independently. Keep the limited probes and register
tests on the existing plan. Price any further
connected runs separately after host results.

For p jobs and d dates give the controller the
request mask for free at its decoder. Let the
controller restrict invitations by independent
fields that can isolate any one job and restrict
the open dates to any singleton. Veto rows belong
to the jobs. Can even a single public feasibility
bit cost pd positions for a fixed calendar message?
Try beating this after charging the public clock
windows, uploads and release. Also compare against
an interactive controller with its own scheduler,
software already holding the calendars, and the
same decisions sent as ordinary messages. Keep
the lower bounds for choosing the jobs and for
accessing the calendar separate.

Use 8 banks by 4 lanes by 4 jobs as a worked
example. Consider doubling the priority width
in jobs and using 256 dates for a larger test
if the entire installation and timing fit.
A deadline, skew or high fan-out problem must
be shown even when the last RX bit looks right.

## One pulse, two uses

[Silence.acts](../../Pinwheel/Collective/FlowSilence.lean)
gives the helper the following transition table.
The next permission is independent of any later
date.

| Before | A | After a veto or closure | After an opening | Effect on any job |
| --- | --- | --- | --- | --- |
| B-held | 0 | B-held | ready | none |
| ready | 1 | A-held | A-held | keep only if allowed on the previous date |
| A-held | 0 | A-held | A-held | none |

[Silence.armed](../../Pinwheel/Collective/FlowEcho.lean)
checks all d+2 slots, including when d is zero.
Let k be the number of dates before the first
acceptable one, d for none. Read the A bits.

    0^(k+1)  1  0^(d−k)

The helper pays **one** relay credit and **d+1**
detector credits. The job register x leaves as
x intersected with the permissions of date k.
The timing of the pulse is the address. No countdown,
comparison against k or memory of all the previous
answers is required at a job. Every job follows its
own fixed list of instructions.

[Silence.witness and fallback](../../Pinwheel/Collective/FlowEcho.lean)
give a selected observation in the same run.
Sampling the very last A bit active low means
“at least one date was acceptable”. This leaves
the register for another action. Include a
separate presence check if an empty team counts
as failure. Later B bits may describe the **new**
team. Interpreting them all as votes of the old
team would be incorrect.

`flow-proof-229..230` checked in Lean with
standard axioms. This is an ordered macro.
The [observation contract](../../Pinwheel/Collective/FlowListen.lean)
still requires a timing environment and a
detector and policy that can finish.

### Reuse decision

Do not accumulate a spent helper at every stage.
Try to return the helper to ready without changing
one bit of the permission register. Park the live
jobs on B, clear A and use the newly available helper
to recreate precisely the retired set while B clears.
Try proving or beating three slots for this interface.
Test zero, one and at least two job sites separately.
Allow arbitrary legal offers and listeners fixed before
the register is known. Test removing the arming vote
by using a ready helper just as a listener on the
first date. Account for where closed dates are
specified and for all detector and relay charges.
The limits above apply.

## How much does reusing this site cost?

The answer depends on how many *different incomplete*
job registers can reach the boundary. Specify any
nonempty family of possible registers. Count distinct
ones missing at least one job. Restore the helper
to ready and leave every job bit alone. For fixed
code and an installed group covering every job the
minimum is

| Incomplete registers | Slots | Includes the unrestricted problem for |
| --- | ---: | --- |
| None | 1 | zero jobs |
| One | 2 | one job |
| Two or more | 3 | two or more jobs |

[The lower bound](../../Pinwheel/Collective/FlowReclaim.lean)
works even for macros which use the extra phase
inside. Enter with every A hold at 5. This is
one of the representations required by the contract.
No code of length zero can wake the helper. Whenever
a job is missing, the helper and that job both start
at 5. Their first transition agrees, independent of
what either listens to. One slot cannot separate them.
To separate them in two, the first must wake them
both. A further transition from the same held phase
would still agree. But waking from 5 needs no A
renewal **and no B vote**. This makes every job
ready, erasing all inputs of this kind. One remaining
slot cannot reconstruct two different final registers.
This proof does not cover a caller that guarantees
some more restrictive phase at entry.

[The matching programs](../../Pinwheel/Collective/FlowRestart.lean)
need no additional site. For the full register just
expire A. For one incomplete register Y, let the
jobs outside Y vote at A against everybody. In the
second slot the helper votes at A against the jobs
outside Y. Expire A in both slots. On input Y
the first vote is silent and the second writes Y.
On full input the first vote stops everybody and
the second releases them all.

The three-slot solution is a **general masked write**.
From X produce (X ∩ K) ∪ P. Include the helper among
these sites. To reclaim it choose K = everybody,
P = just the helper.

1. Use [Binary.A K](../../Pinwheel/Collective/FlowBinaryStep.lean).
   Ready sites in K park on B. Other ready sites
   join the old A holds.
2. Binary.B with an empty mask releases A. Nobody
   could send. The old X ∩ K stays on B.
3. Everybody now free votes at A against the complement
   of P while B clears. These voters are exactly the
   sites outside X ∩ K. Each gets in iff in P.

Thus the caller can admit new participants while
reclaiming the helper at the same cost. The two
masks are local. All public marker bits are fixed.
The first two steps come from the two-setting
dictionary and the last from the earlier fallback
construction. `flow-proof-231..232`, standard axioms.

### Start on the first date

[Silence.beginScan](../../Pinwheel/Collective/FlowBeginScan.lean)
saves the separate arming slot. On the first date
let the ready helper **listen at B**. A veto puts
it on hold, silence leaves it ready to fire. Closing
the first date now needs an actual B vote, which
the helper itself supplies. Later closures need
only the renewal marker. A marker on the first
date alone cannot stop a ready site.

`relation` and `gives` preserve the register,
the entire A word, every selected A observation
and the d+1 detector credits. The helper needs one
relay offer plus an extra offer iff the first date
exists and is closed. This changes where one bit
of the calendar enable must be uploaded. With no
dates the forced fallback still works. The first B
answer need no longer tell us whether a job objected.
Local `flow-proof-233`, standard axioms.

## Use the interface

[The library](../../Pinwheel/Collective/FlowLibrary.lean)
names just two helper boundaries. `available` means
the ordinary direct job bits plus a ready controller.
`spent` has the same job representation and an A-held
controller. This distinction is checked at a join.

| Stage | In → out | Slots |
| --- | --- | ---: |
| load x | all free → available | 1 |
| screen ds | available → available | number of fields |
| equip (policy r) | available → available | T from r |
| scan g f l | available → spent | d+2 |
| recover c | spent → available | 3 |

Each field gives the controller one local enable
bit and each job a private membership bit. When
enabled it retires its members. Load is the very
same operation, using the complement of the
requests for membership. `equip` routes a program
that works on the job register alone around the
controller. `calendar` combines scan and recover.

[The meeting](../../Pinwheel/Collective/FlowMeet.lean)
uses these rows literally. Invited jobs elect a team,
which then selects a date. The last A vote reports
failure, even if a later program needs the helper
and the full resulting register. `device` proves
the active-low read under the original wiring and
readout hypotheses. The result allows empty teams.

[Exchange a stage](../../Pinwheel/Collective/FlowReused.lean)
of the earlier queue experiment.

```lean
(repair n a b e).thenDo (equip (lookup f i))
(repair n a b e).thenDo (scan (List.finRange n) k l)
```

`sameCode` proves the first expression emits exactly
the earlier chain. `chainResult` gives its bit
using translation and a shift of the observation.
The second uses the **same** repair controller as
its helper. `calendarResult` shifts the feasibility
bit by the same 2n+1 slots. No host exchange,
new site, or separate scheduling proof is needed
at the seam. Local `flow-proof-236..238`, standard
axioms. These are joins of Lean models.

### Can priority shorten an address?

Assume all p jobs request. Compare two tasks.

1. Exactly one job must hear an invitation. For
   s fields the earlier [middle layer](../../Pinwheel/Collective/LayersDrop.lean)
   bound suggests at most binomial(s,⌊s/2⌋) choices.
2. Exactly one job must be **elected**. Here other
   jobs can hear the invitation. The priority pass
   itself may complete the address. Can we fit
   256 jobs in nine fields? On the all-open code
   four lanes win, so at least 257 settings are
   needed. Try putting an entire bank in one layer
   and sorting the banks by decreasing weight.
   Keep the same fields for every invitation and
   allow the controller to set an arbitrary subset
   independently. Check all settings and all
   single-job addresses.

The lower bound for a calendar message needs only
the second property. Test it for an arbitrary
controller-independent message from all jobs to
one decoder with the complete controls, including
the date enables. Compare also the opposite
direction and an interactive search. Do not infer
a bound for each individual host from this test.

## Two very different fixed messages

Suppose everybody requests. Fix the field memberships.
Vary only their enables and the open dates at the
controller. The calendars give one possible objection
bit per job and date, independent of the controller.
Call a job addressed if some field setting leaves
just it elected. Assume all p jobs can be addressed.

**Calendars to controller.** The exact cost is pd
bits. This holds for one arbitrary deterministic
fixed-length binary encoding of all calendars
together. The decoder knows all controls. Address
one job and open just one date. Success reads the
complement of an arbitrary entry. Therefore distinct
matrices need distinct messages. Sending the entire
matrix attains it. This also bounds one simultaneous
OR batch where control contributions can be supplied
at the decoder.
[Meeting.Fixed.cost, sendAll and batch](../../Pinwheel/Collective/FlowCalendarCost.lean).

**Controller to calendars.** Now put every calendar
at the decoder. For all-requesting inputs only the
elected team T and open dates U matter. The
[answer equivalence](../../Pinwheel/Collective/FlowAskCost.lean)
is exact.

* No date gives constant failure. An empty team with
  some open date gives constant success.
* Otherwise two settings are equivalent precisely
  when both T and U agree. An all-clear matrix
  detects nonempty U. Give one job vetoes everywhere
  to test whether it belongs to T. When T is nonempty
  give everybody vetoes everywhere except at j to
  test whether j belongs to U.

With M possible nonempty teams and d > 0, this gives
1 + M(2ᵈ−1) distinct functions plus one if the empty
team can be elected. Indexing these functions pays
the rounded up binary logarithm for a single message.

[Meeting.Controls.bound](../../Pinwheel/Collective/FlowControls.lean)
needs only p addresses and one setting with two
distinct winners. Then at least (p+1)(2ᵈ−1)
messages are necessary. The same witness needs
at least p+1 distinct field settings even before
considering the open dates.

For p = d = 256 the two costs are **65,536 bits**
and **at least 265 bits**. If nine fields suffice,
sending those settings and all date enables attains
the latter bound, for a **joint decoder**. To return
the result to the controller add one answer bit.
An interactive controller can instead identify
the few winners and query just their rows. Neither
of these fixed-message arguments lower-bounds an
interactive algorithm, a deployment with replicated
calendars, or the total work of installing the
Pinwheel units. The forward bound is for matrices
encoded before the independent controls, even on the
all-requesting slice. `flow-proof-239..241` check
the access, equivalence, lower bounds and the
matrix round trip in Lean with standard axioms.

### Can one bit and a clock do it?

Consider just the helper as a deterministic reader
of a binary stream. A one means the date is allowed
and unopposed. Keep the instruction to pulse **one
slot later, just once**. Stop after two inputs.
Now feed two more ones.

| Prefix | Needed suffix | Current hold |
| --- | --- | --- |
| 00 | 01 | B |
| 01 | 10 | ready |
| 10 | 00 | A |

[Silence.required](../../Pinwheel/Collective/FlowEchoStates.lean)
proves any summary at this cut contains an injection
of the three holds. They suffice as well. Even a
different program at every date cannot make do with
one bit when that bit is its entire memory across
the cut. It could instead get help from another
site or a restricted input family. The argument
does not impose a size on such designs.
`flow-proof-242`, no axioms.

## The same join works in the executable compiler

[`Register` and `Stage`](../../scripts/collective/flow_stage.py)
check a useful subset of the Lean contract. A
boundary has direct bits and fixed holds. Other
sites are ready. A caller may promise **more**
than the next stage needs. In particular a known
A hold can be used as a direct zero. `+` checks
inclusion, then emits ordinary concatenation.
`route` embeds into more sites. The contract is
a claim by each stage author. Test it or supply
the corresponding Lean proof.

```python
from collective.flow_choice import banks
from collective.flow_silence import Calendar, Date, meeting, recover
from collective.flow_stage import repair

rule = banks(2, 2, 2)
dates = Calendar(8, (Date(True, 1, 2), Date(True, 0, 4)))
s = meeting(rule, 255, (), dates)
t = s.unmetered() + recover(8) + dates.scan()
tape = t.program.split("10")
```

[The scan](../../scripts/collective/flow_silence.py)
asks at A only on the fallback echo. Both cases
above select the second date or earlier on an
eight-job register. Leave out `recover(8)` and
the second join fails. Replace the first part
by `repair(q)` for an eight-job queue and go
straight to `dates.scan()`. Nothing changes in
the date compiler. The same routine can restore
the helper for a third scan. All three operations
use the same two vote times and marker schedule
rules. They introduce no new hardware operation.

[The tests](../../test/test_collective_flow_silence.py)
check all calendars through two jobs and two dates
with every fallback and every input. They sample
physical tapes on the raw model, check the family
inclusion test against explicit enumeration and
compose 32 pairs of calendars (seed 94). A veto
after an opening really overlaps the response.
`language-scan-01..03`.

### Nine fields suffice

Give each bank 32 different job codes from one
layer of the nine-bit cube. Use descending weights
7, 6, 6, 5, 5, 5, 4, 4. Within a layer never reuse
a code. At key k a job passes if its code is
contained in k. An absent bit of k enables the
field veto at the controller.

At a job's own key earlier banks cannot have
a subset. Its bank has exactly one such job.
Anything in later banks loses. Hence all 256
jobs can be elected individually. With every
field open four jobs win, so eight bits cannot
suffice for election. A screen alone with these
subset tests would need incomparable codes, thus
at least eleven bits for 256 exclusive invitations.

`address_sweep()` checked all 512 settings and
the [first contact test](collective-priority.md#a-complete-test-for-a-list-of-cuts)
against the explicit bank and lane graph. With
all requests present there are 272 distinct
results. One is empty. The other counts, by
team size one through four, are 256, 7, 2, 6.
The backward cost with 256 dates is therefore
**exactly 265 bits** under the stated assumptions.
The forward message costs 65,536 bits. These
numbers will price the installed demonstration.

### Decide how to compare the compilers

At `b099d807` compile identical source descriptions
independently in Lean and Python. Give Lean a tree
of blocks and the actual inputs. Use the existing
Plan proofs, label the jobs by left-to-right
position and check all private and shared TX
strings. Give it the same queues and tables as in
the [first replay](collective-language.md#both-replays-preserve-the-handoff-and-the-failures).
Include the [two-site timing read](collective-readback.md#a-two-site-reader-reaches-both-minima).
Keep the same partition limits. No new protocol
facts or host results should enter either compiler.

Try three demonstrations.

1. The single listener edit after 0 and 64 waits.
   Include the silent wait corruption, or a delay
   that breaks its promised register.
2. Two appointments using the **same** helper.
   The first should succeed on both inputs, write
   different teams and change the second answer.
   Also replace the initial election by repair.
   Test a missing response. Sweep all four old
   delay axes on a smaller instance.
3. 256 jobs and 256 dates. One adjacent input
   changes feasibility on the last date. Use all
   nine invitation fields and all 15 election
   slots. Count three public nets at every fast
   tick from cold boot, as for the
   [fleet comparison](collective-opportunities.md#try-the-400-vehicle-fleet).
   Compare to both directions, an interactive
   alternative and a host with local data.

Measure all clocks, controls, payments and the
cost of landing on the deployed packet interface.
After validation consider a source-only pilot up
to 23 million chip edges in total, on the existing
bank with up to four processes. Revisit the digital
replay budget separately. Stop on mismatched
lowerings or broken comparisons. No new board
assumptions or device changes.

### Two compilers on the same description

[Choice.Tree](../../Pinwheel/Collective/FlowPolicyTree.lean)
takes a block of n+1 tied jobs, a concurrent
award to both children, or a preference. Its
plan carries the three prices and correctness
arguments. `order` and `bijection` verify the
left-to-right wire numbering, including unbalanced
trees and ties. [Tree.roundTrip](../../Pinwheel/Collective/FlowPolicyCode.lean)
proves a postfix interchange format. Local
`flow-proof-260..261`, standard axioms.

[The example driver](../../scripts/collective/flow_examples.py)
sends a tree or the repair rows, fields, requests
and calendar contents to the
[existing emitter](../../scripts/CollectiveFlow.lean).
It can also send the choice of timing bit and
wait or a full register of phases. No computed
votes or TX strings enter Lean. Check that every
public and private TX bit agrees, including the
selection mask and the drain tail. Compare the
packed result against raw clock replay separately.

Preserve this version of `Library.chain` for the
first comparison, `language-circuits-01`. The
first case took 0.899 seconds including startup.
The run is slow at larger requests. The library
still uses [function labels](collective-core.md#full-split-comparison).
Try using the existing verified relabelling inside
`Adapter.table` too. Keep the same instructions
and the original proof that the queue program is
identical to the earlier lowering. Use the small
limits above.

### The adapter now uses the fast planner

At `bcef4180` the first process had used
124.79 CPU seconds after 126 seconds elapsed.
I ended the single reference compiler at this
point (exit 143). It had completed nine requests
and was compiling the first three-job table,
zero-based case 9. This is a manual stop and
a partial result, with the input in
`language-circuits-01/run.log`.

[Adapter.same](../../Pinwheel/Collective/FlowAdapter.lean)
uses the earlier vector planner and proves equality
with the original definition. This changes the
default **library** path. `Library.sameCode` still
holds. `flow-proof-262`, standard axioms. At the
same inputs the entire 14-case comparison in 02
finished in about 1.6 seconds including startup.
This improves offline compilation. The time spent
on the wire is unchanged.

Run from the checkout, substituting a batch name.

```sh
PYTHONPATH=scripts python3.12 -B -m collective.flow_examples small
```

| Batch | Tag suffix | Requests | Slots | TX cells checked | Raw port ticks |
| --- | --- | ---: | ---: | ---: | ---: |
| small | 02 | 14 | 6,068 | 324,108 | 3,081,600 |
| large | 03 | 2 | 566 | 1,182,316 | 12,369,840 |
| trees | 04 | 1,058 | 12,692 | 962,600 | 9,206,016 |
| timing | 05 | 780 | 11,704 | 1,446,414 | 14,277,912 |
| queue | 06 | 450 | 5,625 | 482,925 | 4,672,800 |
| Total | | 2,304 | 36,655 | 4,398,363 | 43,608,168 |

All emitted cells and raw-clock predictions
agreed. `trees` uses every expression through
five jobs and seed 894 for inputs to one or
two scans. `timing` includes the redundant
seventh tick and all words through four sites.
`queue` goes from one through nine jobs,
seed 64. Local reports and content hashes are
in `build/collective/language-circuits-*/run.log`.
These independent emissions compare the compilers
on selected inputs. The transport protocol,
simultaneous connections and gates are a later
check.

### Source pilot

The [four suites](../../scripts/collective/flow_example_pins.py)
are `timing_cells appointments appointment_controls calendar_matrix`.
Run in that order with `scripts/check-collective.py`,
`--source-only --tag language-scenes-source-01`, and
one `--suite` per name. Expect **17 sessions and
20,977,395 edges**, within the 23 million limit.
Keep the two intentionally changed programs
separate from the three failed deliveries.
Use the [existing bank replay rules](collective-arbitration.md#replay-decision).

Local `language-scan-04..09`. The raw sweep
finds the same 14 common successes out of 81
settings for each pair of short timing and double
appointment cases. Private TX on time, select at
most one fast tick late and skew at most one slow
tick between final marker and table. Check each
input individually too. Attempt 08 tried a damaged
election which also changed the final register.
09 replaces job 2 with job 3 when only job 0 will
remain. This preserves the final register and count.
The [intermediate check](../../test/test_collective_flow_examples.py)
alone catches the wrong team in this example.
Twenty focused tests pass.

### Connected decision

The pilot at `282751c5` passed in 793.664 seconds.
All 17 cases, 20,977,395 edges, trace digest
`9ba4fed0d45f289389fedd723654c368485977bff70d1622d95971c8a1887d89`.
Use `language-scenes-01` with the same four
suites, no `--source-only`, the verified
guard-03 netlist and models as in the
[earlier check](collective-protocols.md#simultaneous-pin-experiments).
Allow 21 million edges each for regeneration,
RTL and zero-delay gates, one attempt, at most
four simulator processes, one concurrent proof
thread. Preserve all observations. Require both
digital results to match byte for byte and match
the pilot allowing just source mode and bank
partition metadata. Keep a changed result or
a failed delivery in the negative controls.
Stop on disagreement or resource pressure.
No local change to the candidate, PDK or driver.

### The two 777-device calendars passed

`language-scenes-01` at `e6a5ac7c` took 10,138.883
seconds. All 17 source records matched after
removing the mode and partition fields. The
RTL and zero-delay guard-03 gate records were
byte-identical, including the incorrect outcomes.
20,977,395 edges per replay. Same trace digest
as the pilot. Both result digests are
`60425078c81f125dafcefe79f2d34efc65c0abc07f43668f6e90a9b2c5662a25`.
One private edit moved the final sample four
ticks and flipped the bit. Both installations
use 777 host ports, 262 nets, 1,554 words,
13,234 commands, 591,158 TX bits, 3,270,377
ticks of port service and 9,787 slow clocks
including cold upload and release. No physical
fanout or rate follows from the replay. Keep
both runs locally, including partition traces
and controls.
