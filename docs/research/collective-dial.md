# What if a wire were an addressable table?

## The comparison

At `3f6e249a` the [22-chip program](collective-quiet.md)
has one unexplained regularity. A grant late by
one tick behaves exactly like deleting a dependency
in 4,096 tests. Try to give this a meaning at the
source level for **all** inputs, rosters and
questions. Keep the earlier evidence at its
recorded revisions.

On the same connections try addressing any
earlier entry on the inhibition bus. Keep every
guard, opcode, output assignment and START
operand. Move time from the prefix into the
delay after the guard. Can we select a previous
job, choose which of its events to act on,
and still make an offer at our assigned date?
Can a timing fault become an exact edit to the
program, including through feedback?

* Seek a **compositional** guarantee. Independent
  integral lags 0–2 throughout, also allow 3 or
  4 on blocker taps. Test a guard up to eight
  times. It must match immediately or after
  5–7 clocks, with no interference from another
  date. The last condition should be challenged.
  Require the same grant apertures, reader
  deadline and clean completion as before.
* Keep one setting local to each listener.
  Count distinct grant functions separately
  from functions a continuation can observe.
  Check a table of all pairs using packed
  columns, up to 155,925 programs, seven
  rows, one operation per column of 4,096
  assignments. Check packing independently
  with scalar cases. Compare with full mask
  sweeps for chosen programs and with
  independent digital replay for a few.
* Use the [existing limits](collective-language.md#comparison-contract)
  and [short path](collective-showcase.md#short-path-to-test).
  Keep fresh `quiet-*` or `dial-*` attempts.
  For each small digital comparison use up
  to a million chip edges and ten minutes.
  Keep the earlier cases and failing controls,
  and define any larger replay here before
  starting. One proof thread alongside a
  workload. No physical or competition changes.

## A small theorem to start with

This [arithmetic proof](../../Pinwheel/Collective/FlowQuietDial.lean)
needs only Lean Init. Run it separately.

```sh
lean Pinwheel/Collective/FlowQuietDial.lean
```

Put a seven-tick low on a 36-tick calendar.
A missing request starts at −11 relative to its
date. A grant starts at −2. A refused request
starts at +3 through +5. Each path adds 0 to 2.
Listen for the first high on or after time −s.
A useful schedule keeps every other date out of
the first eight samples, gives a first-sample
answer independent of delay, and waits either
zero ticks or 5–7. This preserves the three
events at the next transmitter.

**Exactly** these advances from 0 through 35
meet that contract, for any possible other dates
and valid pulses. `advances` proves both directions.

| Clocks early | When must the listener wait? |
| ---: | --- |
| 0 | The earlier job won |
| 9 | The earlier job was never requested |
| 12 through 22 | Never |

For example 8 fails. A skipped pulse on a
zero-delay tap releases after only four misses.
23 can encounter a late refusal from the
preceding date. This is a local contract with
arbitrary surrounding pulses. An actual
workload may admit more schedules.

Use 0, 9 or 18. Add whole periods to listen to
an earlier date on this same wire. A delay of
3 or 4 on the selected tap makes **any** of
these tests pass on the first sample. The
choice no longer depends on the earlier job.
`Dial.test`, `isolated` and `occupied` prove the
per-pulse facts. One speaker per date matters.
The [overlap](../../Pinwheel/Collective/FlowQuietVote.lean)
example with two would break the waiting rule.
Local `quiet-proof-31..32`. This step alone
does not cover instruction timing or feedback.

## A language with two tests

```python
from collective.dial import DEFAULT, avoid, needs
from collective.quiet import install
from collective.showcase import BOOK

p = DEFAULT.edit("B", 2, needs(0))
network = install(49, 62, 2, BOOK, program=p)
```

[`avoid(i)`](../../scripts/collective/dial.py)
asks that job i did not win.
`needs(i)` asks that job i was requested,
**even if turned down**. `None` removes
the condition. The local request must still
be set. The first test implements a greedy
conflict. The second is equivalent to
prefiltering the destination request by
another party's bit. The [installer](../../scripts/collective/quiet.py)
sees only the rule when compiling a listener.
Each actual request stays in its own START.

B publishes entries 0 through 4 at dates
1 through 5. A publishes only 2 at date 4
and 4 at date 5. The compiler
checks the available addresses. For B2
the five advances are 0, 9, 18, 36 and 45.
Only two durations change. Shorten the
prefix and add the same amount to the delay
after the guard. The 91 installed words,
22 chips, ten nets, host clocks and runtime
schedule have the same **cost** for all
these choices. Reprogramming a rule does
require changing the image.

### Identify a hidden rule

Ask for jobs 0 and 1 at A. At B, ask for
2, then 1 and 2, then 0, 1 and 2.
One new request per step. Job 2 is the
first vacancy if B2 loses. Otherwise it
is job 3. With the original roster and
question 0010 this becomes 1 or 0 in RX.
Read the three returned bits in order.

| Advance | B2's rule | Three replies |
| ---: | --- | --- |
| 0 | avoid(1) | 010 |
| 9 | needs(1) | 100 |
| 18 | free | 000 |
| 36 | avoid(0) | 001 |
| 45 | needs(0) | 110 |

This is optimal among tests that observe
just **one bit per trial** and must identify
five possible behaviors. Even two adaptive
tests have only four leaves. Do not use
this to identify a unique physical cause.
Delay B1 → B2 by one extra clock and the
first two programs also return 000.

[`quiet-probe-01`](../../scripts/collective/dial_trials.py)
ran all seven cases on directly connected RTL.
Per case, one upload, three rounds through
RELEASE, no reset between them. 5,434 clocks
from reset, 251 commands, 61,513 active
port clocks, 119,548 chip edges. The decoder
gets only the three accepted RX bits.
The checker also compared each chip's drives,
inputs, BUSY and responses. The three 000
signatures have different full pin histories,
including the upload. See the six raw sample
differences below.
See `build/collective/quiet-probe-01/passed.json`.
The evidence about reuse across RELEASE here
is digital.

### Distinguish the programs

```sh
PYTHONPATH=scripts python3.12 -B -m collective.dial_trials
PYTHONPATH=scripts python3.12 -B -m collective.dial_count
python3.12 -B -m unittest test.test_collective_dial test.test_collective_quiet
```

`quiet-dial-01` and `dial-finite-01` used
seed 1305. One random program, book and
question per request pair. All 4,096 passed
the [interval check](../../scripts/collective/quiet_pins.py).
For odd A allow lags through four on all
blocker paths. 883 changes of grants, 86
changes of answer. All agreed with dropping
exactly the rules with a late source tap.
`dial-unit-01` passed ten tests.

B has 3 × 5 × 7 × 9 × 11 choices. A has
3 × 5. [Count](../../scripts/collective/dial_count.py)
the functions by comparing packed truth tables
over all 4,096 inputs. `dial-counts-01..02`
match. The second also compared the individual
provider tables with all scalar schedules and
counted parity.

| Observation over all inputs | Distinct functions | Largest class |
| --- | ---: | ---: |
| All grants | 155,925 | 1 |
| First vacancy | 149,981 | 4 |
| Crew on roster 3067420 | 149,981 | 4 |
| Final bit on that roster with question 0010 | 147,463 | 9 |
| Parity of vacancy | 149,981 | 4 |

These are finite counts for the specified
program family. The last row suggests a
general test. If two first vacancies ever
differ, silence every input strictly after
the earlier one. The two new vacancies should
now be consecutive. Check whether a single
well chosen yes/no question is as discriminating
as reading the full address across repeated runs.

## One execution theorem

The [same proof](../../Pinwheel/Collective/FlowQuietClosed.lean)
now takes a program (`Setup`) and a separate
environment (`Board`). Each listener can
address the current or **any** earlier date on
its own wire with any of the three tests.
Each of the 29 blocker taps can independently
take 0–4 clocks. The other 27 taps still take
0–2. No input waveforms or intermediate
results in the execution equation.

* [`accepted`](../../Pinwheel/Collective/FlowQuietVote.lean)
  characterizes a first match exactly. The
  effective greedy graph has an edge only
  when a listener tests a grant that can
  reach it in time. Precondition a request
  on the earlier original request only when
  listening for its absence on a timely path.
  `occupied` uses one source per addressed
  date to fix a losing wait.
* [`paid`](../../Pinwheel/Collective/FlowQuietBid.lean)
  bounds the compensation in the real delay
  field. [`repay`](../../Pinwheel/Collective/FlowQuietJob.lean)
  preserves the pulse and the time when the
  next row can start. Therefore the same
  vacancy, race and question proofs apply to
  the new effective requests and conflicts.
* [`Result.interpret`](../../Pinwheel/Collective/FlowQuietTrace.lean)
  identifies the received bit with the two
  least solutions. [`defaultAnswer`](../../Pinwheel/Collective/FlowQuietBaseline.lean)
  recovers the prior editable source on every
  ordinary board. Same limits at the beginning
  and end of the Ready execution as
  [before](collective-quiet.md).

Local `quiet-proof-33..51`. Only standard axioms.
`dial-images-01..02` matched the old 128
installations. `show-check-dial-01` hit the
kernel reduction limit on one old mixed-delay
case. Keep two timing classes with the exact
delay inside each one. Now the decision can
ignore the precise in-range value definitionally.
`show-check-dial-02` rechecked the unchanged
`show-quiet-02/Check.lean` with the usual limit.

### An exact edit at the output pins

For each listener look up its addressed date.
If its source arrives in 3 or 4 ticks, change
that listener to ignore the date. Keep its
whole-period advance, set its within-date
advance to 18, and compensate the outgoing
row. Return all late taps to delay 2.
[`samePosition`](../../Pinwheel/Collective/FlowQuietErase.lean)
proves that this preserves **every** job's
pulse time, even for jobs later in a chain.

[`equivalent`](../../Pinwheel/Collective/FlowQuietEquivalent.lean)
compares the two actual closed Ready histories.
Every output level and enable, on all 22
participants, at every tick, agrees. The
selected job, winning crew, arrival time at
the reader and stored result agree too.
A probe on the raw input can still tell the
difference. Neither the instruction words
nor the internal states need coincide.
This gives a precise limit to diagnosis
from observing outputs.

[`B2.same`](../../Pinwheel/Collective/FlowQuietSlip.lean)
specializes this to a single slipped path.
It works for **every** input, directory and
question. `B2.three` proves identification
of the five rules from the three final
queues, allowing even different 0–2 delays
in each trial. These are three executions
starting with the installed images, free in
generation 1. The uninterrupted serial run
through three transfers was checked separately.
`quiet-proof-52..54` with standard axioms.

## One bit of evidence

Fix the programs and delays. Let F(x) be the
first vacancy and cut(x, k) turn off both sets
of requests beginning with job k. Then

    F(cut(x, k)) = min(F(x), k).

Earlier decisions cannot see the removed
suffix. At k nobody is asking anymore.
[`clip`](../../Pinwheel/Collective/FlowQuietTrim.lean)
proves this through the feedback equations.
It holds for any timing choices and permitted
delays, including erased rules.

Suppose two different schedules give different
vacancies on one input. Cut just after the earlier
vacancy. It stays put, and the other vacancy
comes immediately after it. Thus if all adjacent
addresses get different colors, testing the
colors on all inputs distinguishes **every**
different vacancy function. In the class of
all such truncating functions this condition
is also necessary. If j and j+1 have the same
color, try the two functions min(x, j) and
min(x, j+1). [`full` and `necessary`](../../Pinwheel/Collective/FlowQuietParity.lean)
check the argument. The 149,981 count is
a finite computation. The equality between
the counts for vacancy and parity is general.

A two-color table suffices. Use roster
`0202020` with question `0010`. An odd
job gives crew 1, an even job gives the
fallback. The [reader proof](../../Pinwheel/Collective/FlowQuietTrim.lean)
gives precisely parity by time 580. The
original roster gives adjacent jobs different
*crews*, so taking the crew preserves the
same distinctions. Its original question
merges some of them.

### A single unknown job

Assume the host can ask only for prefix cuts
of one repeatable workload. It observes the
final bit per trial. No access to contact
times. If all n+1 outcomes are possible,
every positive cut length through n is needed
in a fixed list. Omit k < n and k−1 cannot be
separated from k+1. Omit n and n−1 cannot
be separated from n. All n cuts suffice by
`threshold`. This is a worst case over the
possible answers. Known inputs may help.

**Adaptivity cuts the cost to the least h with
n < 2ʰ.** First test the whole workload. The
parity now fixes every other address as a
candidate. Between any two successive
candidates, a cut has the opposite parity,
so we can bisect the list. In the six-job
example it takes at most three trials.
[`optimal` and `fromTruncation`](../../Pinwheel/Collective/FlowQuietAdaptive.lean)
construct the tree and prove the matching
binary lower bound. Cuts beyond the end leave
the workload unchanged. The adaptive host
does real work **between** trials. This is
different from the unattended choice of job,
crew and answer **within** each trial.

Local `quiet-proof-55..57`. The app restarted
during development of the last file. The first
two had built, no replay was in flight. The
last proof was restored and checked including
the joint axiom report in `57`. The adaptive
readout is a mathematical result. The three
non-adaptive probes above are the pin test.

## Put the three questions on the bench

Replay the five ordinary and two slipped
series above. Per target **seven** three-round
histories, 836,836 chip edges. Compare the
connected RTL traces with the simultaneous
Lean driver and require the same public bytes
on partitioned RTL and guard-03. Use the
[short limits](collective-showcase.md#short-path-to-test)
per target, up to four replay workers and
20 minutes in all for the partition run.
Check the actual command sequence, rule edit
and visible samples separately. Preserve
the observations even on disagreement.

Aim for one editable example. Try a different
guard time and see two compensating word
changes. A reader should be able to form a
hypothesis from three bits before seeing
the answer. Keep the broken link as a
negative control for **which program was
uploaded**. Even a correct identification
of the effective program can get this wrong.

### A three-bit experiment

Open [Program B2](../programmability/index.html#identify).
Select the middle trial. At 328 B2 is testing
whether B1 won. Try the extra tick and click
**+1 tick**. The diagram and scope now point
to the pulse that would have stopped B2.
Change the rule to `needs(0)` and sample all
the way back at 283. Both edited durations
are visible under the circuit.

```sh
python3.12 -B scripts/demo-programs.py --identify 0 --late-blocker
python3.12 -B scripts/demo-programs.py --identify --tag THREE
python3.12 -B scripts/check-program-display.py build/collective/THREE
LEAN_NUM_THREADS=1 lake --no-cache build Pinwheel.Collective.FlowQuietSlip
LEAN_NUM_THREADS=1 lake --no-cache env lean build/collective/THREE/Check.lean
```

With a fresh tag use the first command for one
program, the second for all seven cases. The
number is the advance. Supply 0, 9, 18, 36 or
45. The comparison with the offline page also
needs Node. The generated Lean file checks
the 21 single transfers and the seven three-bit
identifications. Each isolated program has
the same image, schedule and START operand as
in its corresponding transfer. The Python
checker also checks transaction tags, exports
and release in the uninterrupted sessions.
`dial-unit-02` caught a repeated first command
in place of the second.

```sh
python3.12 -B scripts/check-collective.py --suite identify_rules --source-only --tag MODEL
python3.12 -B scripts/check-collective.py --suite identify_rules --tag BOTH --netlist "$NETLIST" --models "$MODELS"
```

Use the same verified dependencies as for
[quiet repair](collective-quiet.md). At
`c592fbac` the simultaneous model in
`dial-source-01`, both partitioned targets
in `dial-pins-01` (344.9 s) and the prior
direct RTL agree. Seven cold histories of
119,548 chip edges each. The digest over
the seven names and public trace identities is
`1ed2848011c43d88a2e64b2f4b0be9cbf20d89aadba1c6c118f2b5d2059fe945`.
The RTL and functional gate result records
also match. Digital only.

`show-identify-01` (12.8 s) and `03`
(12.4 s) reproduced that digest on direct
RTL. `02` separately delayed an **irrelevant**
tap for `needs(0)`. Still 110. The seven
series and this control have their own
generated proof checks in
`show-check-identify-01..03`. The first
version was prepared from the older direct
record, byte identical to the next check.

### Which difference can the observer see?

`dial-difference-01` compared the free run
with each of the others, then
[`compare_free`](../../scripts/collective/dial_trials.py)
in `show-identify-03` checked the following
predictions directly. Compare each slipped
program separately with the timely free program.

* At B2 the host uploads different words.
  From the start through the last release,
  every observed level, output enable, BUSY,
  READY and reply from all 22 chips agrees.
* The **only** raw data input differences are
  at B2 on the leading and trailing edges of
  B1’s three pulses. Relative to each START,
  319 and 326, then 328 and 335, then 335
  and 342. The two slipped programs share
  even these inputs.
* The general theorem is about the level
  and enable outputs and the abstract result.
  Agreement of serial and status outputs is
  an additional observation for this run.
  A program loader can still tell the chips
  apart. Only the RX bits enter the classifier.

### Rechecking the path

* `show-identify-options-01` rejected seven
  incompatible option lists and accepted
  three valid calls. `show-identify-04`
  and `show-check-identify-04` reproduced
  the 12 earlier networks. The slipped
  blocker now has a proved prediction even
  for the default demo. The late grant,
  question and release remain controls
  outside that proof.
* `show-check-negative-01` deliberately
  changed one word, one delay, the second
  trial's rule and the decoded rule in a
  copy of the generated Lean file. Eight
  false goals, including the predicted bit.
* `show-display-07..08` checked
  [the page](../../scripts/check-program-display.py)
  against the public pin records. Each trial
  checks 581 consecutive input, enable and
  BUSY values on all 22 chips. Also verifies
  the B2 first high, images, counts and
  decoded rule. The page starts each trial
  at the first START edge. It does not
  model the serial transfers.
* `show-browser-10` failed to load after
  an incorrectly quoted proof link. Fixed
  the source and asserted no page errors
  at startup. `11..12` passed offline at
  seven widths. 33 excerpts and 28 distinct
  Python files. `dial-export-01` checked
  the first 25 exports unchanged from
  `show-browser-09` and ran the eight new
  files against the corresponding trace
  identities. No page sends code or data
  to a server.
