# Can a date select a later instruction?

Jan 2. At `bc4e8b65` we can publish a detector's
remaining credits as a pulse, turn several pulses
into a [new date](collective-dates.md) and read
one bit. The missing operation is the reverse. Can
a result carried by time enter a scheduled
[Flow program](collective-language.md), even
if nobody knows when the pulse will arrive?

## A candidate connection with the existing slot clock

Use the **second** program's offer strobe. It is
high at 0 and 2 in each twelve-tick slot. On the
other pin put the earlier replies, one low pulse
per date. Try two modes of a single one-credit
stream. Match clock high and line low to import
the first pulse. Match clock high and line high
to import the first missing pulse. Align the first
strobe tick partway through each date. Require
both ticks to agree about its presence, and bound
the number of slots until the first match. What
is the sharp uncertainty budget? Can we do better
when we only want the first hole? Try arbitrary
nonnegative integral wire delays in range and a
one-tick shift on the clock itself. Check whether
no pulse or a wrong clock can lead to silent errors.

On the target slot, the first strobe tick at zero
should match. We cannot use the usual relay's
pulse at 4 and 5. It also fires while arming and
is only one tick long on the last hit. Try a
`drive_wait` with zero mask immediately after
the stream. Its low should arrive at **5 and 6**.
With both markers retained and no delay, only
the bit at 6 is new. With one tick of extra
delay the low should arrive at **6 and 7**.
Both schedules would have exactly the effect of
adding a B vote, on the entire public waveform.
Test the necessity of the markers and the bound.
Follow it from a real Raw pin through START to
the last fetch. Use the ordinary program and
meter as the consumer, without a synthetic
participant emitting the answer. All installers
must remain independent of that answer.

## Try it on an actual disagreement

Take the [two schedulers](collective-cover.md).
Use one passive listener for each job to record
when it has any grant. With both markers kept,
the remaining credits should indicate the job
index, or the end of the list for no grant. The
first hole should then select the highest priority
job that neither provider covered. Include an
extra slot at the end for the all-covered case.

Challenge the price of this route. Have each
provider **retire the winner at its own vote**
and also retire its blocked neighbors as usual.
Each winner should publish the time of its
grant. A blocked neighbor will publish that
same date. Repetitions would cost nothing at the
receiving guard. Ignore the dates of sites that
retired before the first job, and ask for the
first missing date. Can we omit every passive
site and preserve the complete stream of grant
decisions? State what this costs in final state.
Look for counterexamples to using the same
device for a different class of continuations.

The second program can offer the selected job
to a group of standby crews with private
availability schedules. Try a distributed
lookup, then another priority allocation.
Contrast with saving the entire set of gaps
and using it directly. Compare a CPU that sees
the data, polling or exchanging the two lists,
handing the date to a host, running the two
programs separately and doing the work in one
longer program. Price data placement, time to
the vote, time to release, host traffic, extra
devices, public and private wires and timing
assumptions. The useful test is whether a fixed
connected installation can implement the whole
chain. Also look for a case where the idea loses.

## Comparison

Use the [same contract and small comparison limits](collective-language.md#comparison-contract).
Continue one proof thread during the calendar
replay. Test the new use of the strobe in Lean,
against concrete pulse traces and clocked programs.
Check all small marker settings and integral
delays. Decide connected comparisons separately
after pricing and the source pilot. Use fresh
local receipts and preserve failing runs.
Keep the running driver and candidate intact.

## A complete slot interface

[Return.width](../../Pinwheel/Collective/FlowReturnWindow.lean)
charges D ticks for uncertainty on the incoming
pulses and C ticks for lag on the clock. All are
nonnegative integers. A slot's strobe samples
come together at u+x and u+x+2 relative to the
date origin, with x in [0,C]. The lag may vary
between slots. A pulse at a date lasts W ticks
and starts between zero and D ticks late.

Both samples give **exact membership** for all
pulse sets and all permitted lags if and only if

    D ≤ u,   u+C+2 < 12,   u+C+2 < W,   W+D ≤ 12+u.

Consider a pulse delayed by D, an on-time pulse,
a later on-time pulse and an earlier pulse delayed
by D, respectively. These four tests are necessary.
They suffice since the earliest test at any position
must see even a late pulse there, and every other
pulse is either over or still to come.

For the first **missing** date, we can relax just
the second inequality to u+C < 12. We need the
first sample at the hole to be correct. The second
matters only on preceding, occupied dates. For
example W=17, u=11 allows D=6 with C=0, although
the second sample could see a pulse from the next
date. [Return.reach](../../Pinwheel/Collective/FlowReturnWindow.lean)
proves that either problem admits some u and W
**exactly when D+C ≤ 9**. At the limit choose
u=D and W=12. This is a statement about the stated
strobe test, with arbitrary dates, including
neighbors of the missing one. A lone known pulse
admits other tests.

### How the result gets back in

[Pick](../../Pinwheel/Collective/FlowReturnPick.lean)
numbers the selected slot from any chosen offset n
in the date alphabet. This lets one skip earlier
pulses, including a setup round. Use the exact
membership contract for either polarity, or the
weaker one for absence. The first match occurs at
the **first** strobe tick of that slot, provided
an answer exists in range. Start from a known
first armed tick with no earlier match.

[The adapter](../../Pinwheel/Collective/FlowReturnAdapter.lean)
uses three rows with idle released.

1. Guard one stream credit. With the date wire
   on raw 0 and strobe on raw 1, match binary
   10 to find presence or 11 to find absence.
   Neither stream phase drives a wire.
2. On output 0 sink the public line of the
   receiving program for one `drive_wait` with
   empty guard. This lasts exactly **two** ticks.
3. HALT.

[Adapter.exact](../../Pinwheel/Collective/FlowReturnOverlay.lean)
checks every tick of every twelve-tick slot,
including the other votes. The sum of clock lag
and return-wire delay must be at most one tick.
For the selected slot there is a sharp test
against arbitrary preexisting votes.

| Total lag | Ticks driven | Requirement |
| ---: | --- | --- |
| 0 | 5, 6 | Keep both renewal markers |
| 1 | 6, 7 | Any markers |
| ≥2 | tick 6 missed | Fails with a quiet B |

With both markers there is now exactly the wave
that an extra B vote would produce. An existing
B vote wins nothing extra. The remaining slots
require no special markers. Pulses from a later
date cannot break the answer after the adapter
has matched once.

These are proofs with accepted START, stated
fetch rows, correct contacts, first match in
range, timing contract and no restart. The
existing physical program has to supply the
strobe and the preceding pulses. The proof
does not turn a missing deadline into a fault.
A clock stuck low can leave the guard waiting.
Local `flow-proof-318..321`, standard axioms.
Check both the digital installation and
counterexamples independently.

## A repeated connection to test

Give each deadline B one listener mask. A site
listens in that slot precisely if its bit in the
corresponding table row is zero. On the selected
vote this loads a register whose ready sites are
the ones of that row. Keep both renewal markers.
After the row window each ready site can retire
on its own A vote at the time of its index. Keep a
last, always eligible site for the empty row. Have
a third program look for the first **occupied**
date starting immediately after the row window.
All sites that heard the earlier B should be out
of range. Try this to assign an available standby
crew to the first uncovered job. Include the
all-covered row, without an unnecessary repair.

This would compose a query for absence with one
for presence. Unlike forwarding a measured edge,
both connections should put the next signal at a
new strobe time. Try the most unfavorable allowed
delays at each stage together. Test the opposite
predictions of omitting the skip, renewing the
wrong side and processing every vacancy.

Use [the same limits](#comparison). Verify every
program separately against the addition of a
fresh always-ready sender **only** in the
reference calculation. The physical connection
must have no such sender. Account for the
different wire waveforms during drain. No
numerical answers, private dates, phantom voter
or data-dependent script length in the installer.

## A compiler rule beyond priority scheduling

Take a setup slot, then n jobs with both markers
kept. Each site has exactly one potential speaking
turn over the n jobs. Its request, blockers, side
and other listeners can be arbitrary. Add each
speaker to the listeners of its own side in that
turn. Send every detector's terminal pulse, ignoring
the date from setup.

**The first empty job will supply a B vote in
the corresponding slot of the next program.**
If every job had some grant, slot n gets the
vote. This uses zero passive sites and one
three-row adapter. The original grants can
include duplicates.

1. [The change preserves all votes and relay bills](../../Pinwheel/Collective/FlowReturnRetire.lean).
   It can only affect sites that will never speak
   again. Induct on the unmodified future speakers.
   This argument allows arbitrary renewals.
2. [A new retirement occurs precisely on a vote](../../Pinwheel/Collective/FlowReturnDates.lean).
   When a job gets a grant, at least its speaker
   retires. Other affected sites can retire at the
   same time. If nobody speaks, no ready site can
   retire. With both markers kept, a spent site
   stays spent. The date N−bill is the index of
   the retiring slot, with N the length of the
   entire word including setup.
3. **The terminal hole needs care.** Without the
   [speaking-turn condition](../../Pinwheel/Collective/FlowReturnAssigned.lean)
   the tempting argument is false. Run one job
   that gets a grant, with a second unused site
   that hears no vote. The winner publishes 1.
   The spare publishes 2. After skipping setup
   the first hole is past the end of the two-row
   receiver. A site with a turn must already be
   spent by then or spend itself at that turn.
   Hence the final [address is always in range](../../Pinwheel/Collective/FlowReturnGap.lean).
4. [Return.bridge](../../Pinwheel/Collective/FlowReturnLink.lean)
   composes the result with the actual detector
   drains, width-twelve pulses and the adapter
   engine through the new public waveform. Allow
   eight ticks of detector-wire lag. Use phase
   eight. The sum of maximum strobe displacement
   and reply delay can be one. The assumptions
   include the split program and drain contracts,
   the real pin connections through the last
   possible match, one accepted START, no restart
   and both markers on the selected slot. This
   does not by itself simulate either host or
   the later machine consuming that waveform.

One can preserve all winners and get the **same
address** with one additional site per job. At
job j it listens to both votes. If either answers,
it gives date j after subtracting the setup slot.
Otherwise it gives date n. If every job has an
answer there is no site left to say n. This also
leaves the complete bitmap of missing jobs. The
zero-site construction consumes the winners and
leaves no bitmap. Neither one checks that there
was just a single grant. This is outside the
[passive lower bound](collective-cover.md) on
two separate grounds.

Local `flow-proof-322..326`, standard axioms.

## Price and pilot

[An executable example](../../scripts/collective/flow_date_cases.py)
uses two providers. Job numbers start at zero.
Change only provider A's request for job 2.
It now blocks 4 which no longer blocks 5.
Provider B covers 1, 3 and 5 independently.

| Request | A grants | First gap | Eligible crews | First match | Crew 1? |
| --- | --- | ---: | --- | ---: | ---: |
| absent | 0, 4 | 2 | 1, 2 | 1 | 1 |
| present | 0, 2, 5 | 4 | 2 | 2 | 0 |

The [installer](../../scripts/collective/flow_return_install.py)
has no need to know the addresses. A program may
contain extra slots after its selection window.
The caller promises an answer in range. Compare
to [adding a sender](../../scripts/collective/flow_return.py)
and to independent [raw ticks](../../scripts/collective/flow_return_raw.py).
In the 63-device version, 12 sites retire in the
first stage, four form the directory including
fallback, one poses the question. There are 24 fast
ports and 39 slow ones. Keep all the original
registers for six more sites and 18 more devices.

`language-return-01` passed ten focused tests.
`language-days-price-01` puts the five-suite
[comparison](collective-dates.md#comparison-to-finish-the-first-free-tests)
under 2.70 million edges. `language-days-preflight-01`
passed five connected source cases, including the
second request, a detector serving two layers, an
all-served answer and simultaneous START times.
Proceed to the full source pilot with fresh tags.

### A reader need not be last

`language-dates-source-01` at `49b6fb33` passed the
first three suites. The paired check in `return_jobs`
then raised `Expected one changed RX bit`. The check
assumed that the last device was the reader. In the
[one-job reproduction](../../scripts/collective/flow_date_cases.py)
use `forward(Pair(Jobs((0,), k), Jobs((0,), 0)))`
for k=0 and 1, query mask 2. The only changed
reply is packet index 1 on port 16. Port 17 is
the adapter. Local `language-days-port-01` retains
the failure. Compute and record the reader's
installed position in both backends. Require
that **only** its RX bit changes and keep all
earlier checks. The reproduction passes in
`language-days-port-02`. Rerun the whole pilot
as `language-dates-source-02` with the same
limits. Require the three saved suites to match
apart from this new position field.

### A single program as a control

[One program](../../scripts/collective/flow_date_rivals.py)
keeps the original jobs. Elect the first missing
job by letting each gap silence all later gaps
including a last sentinel. At that slot each crew
listens if unavailable. Use the same election on
the remaining crews. When only crew 1 matters,
stop after 1. No crew has to publish an address.
The original two providers and individual crews
can still set their bits independently.

```sh
PYTHONPATH=scripts python3.12 -B -m collective.flow_date_rivals
python3.12 -B -m unittest test.test_collective_flow_date_rivals
```

| Six jobs | Chips | Fast / slow | Nets | Words | TX bits | Commands | Service | Wall |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Three programs, retire | 63 | 24 / 39 | 28 | 144 | 1,675 | 379 | 92,993 | 2,690 |
| Three programs, preserve | 81 | 30 / 51 | 34 | 174 | 2,089 | 475 | 116,549 | 2,690 |
| One program, preserve | 75 | 26 / 49 | 28 | 150 | 4,015 | 454 | 111,467 | 2,367 |
| One through crew 1 | 69 | 24 / 45 | 26 | 138 | 3,323 | 418 | 102,629 | 2,311 |

Wall counts slow clocks from cold reset through
release. Service sums active frame lengths in
their own port clocks. All prices include one
RX bit. The first row saves service and TX
relative even to the shorter comparison. It
costs more elapsed time and two more nets.
If keeping the registers matters, the single
program looks particularly good. Its two-word
images have shorter cold uploads. No claim of
optimality. Local `language-rival-price-01` and
`language-rivals-01`. Raw checks include all
64 two-crew tables at three addresses, each first
gap, each question and both layouts.

### The directory produces dates

[Return.address](../../Pinwheel/Collective/FlowReturnRow.lean)
uses one virtual offer on B, by an index outside
the actual crew list. In a directory with L pages
before the chosen row and R after it, every crew's
detector produces either L (unavailable) or
L+1+R plus its index in the list (available).
Ignore the first L+1+R dates and test for presence.
[Return.assign and Return.call](../../Pinwheel/Collective/FlowReturnRow.lean)
give the first available crew and its B waveform
when the real detectors emit these dates, their
pulses and the strobe reach the reader under the
same timing contract, and there is a fallback.
Local `flow-proof-327`, standard axioms. No spare
physical voter assumed in the cost model.

Close the remaining wiring implication under
the [connected check](collective-dates.md#connected-verification-decision).
Try adding the adapter's actual output to the
real relay bus. Can we obtain the specified
pulse dates without an assumed detector result
or physical proxy? Keep the prepared starts,
actual raw contacts, postamble and bounds on
the wiring explicit. Limit this to the proof
thread while the packet replay runs. The short
tag `language-dates-01` used in that decision
was already the unit test log. The runner
refused it before simulation. Keep that log.
The single digital attempt uses the fresh
`language-dates-pins-01` at `547afe33`.

## A compositional interface

[Offers](../../Pinwheel/Collective/FlowReturnChain.lean)
has three arguments. Give it the extra physical
drive, the number of possible addresses and the
predicate whose first witness we want. It says
that some address in range is the first witness
and **every** underlying pair of votes will be
seen as though an extra B vote had been made at
just that address. Keep both markers there. The
programs supplying the original votes can be
unknown.

* `fromJobs` packages the conclusion of `bridge`.
  A source of n jobs offers n+1 addresses.
* `Offers.thenAsk` takes such a signal, a fixed
  table of the indicated length and the
  receiving installation. There must be some
  eligible entry in every row, e.g. a fallback.
  The result is **another Offers**. Its size is
  the number of crews. Its predicate at j says
  that crew j was available in the selected row.
  The same rule applies again. The time of the
  new offer is measured against its own strobe.
  Each data-wire allowance of eight ticks and
  each one-tick total clock and reply allowance
  applies locally. The number of devices and
  wall time still grow with the chain.

[Joined](../../Pinwheel/Collective/FlowReturnFeed.lean)
connects the incoming signal to the actual relay
bus. Only real sites need prepared starts or
contacts. The [credit argument](../../Pinwheel/Collective/FlowReturnWires.lean)
follows both families through the blank and then
through detector emission. [Installed.read](../../Pinwheel/Collective/FlowReturnBook.lean)
uses an installation in which **all** pages are
passive. Replacing the logical voter by the
actual wire preserves each crew's pulse. This
discharges the premise on dates in `Return.call`.
The proof still assumes the programmed TX
contacts, the preparation of the guards and
the drain and timing contracts. Host transport
and physical delay are separate.

Local `flow-proof-328..331`, standard axioms.
Finish the six-job verification by connecting
the final question to the RX sample. Use just
the proof thread in the existing replay budget.
Test an arbitrary membership mask. Keep the
real drain and measurement contacts visible,
including the last possible meter hit.

## The last bit

[The meter](../../Pinwheel/Collective/FlowReturnMeasure.lean)
sees the real bus, including the extra drive in
each slot. At the blank it stops watching votes.
Use its ordinary drain through interleaved gaps.
[Offers.test](../../Pinwheel/Collective/FlowReturnQuestion.lean)
takes a fixed Boolean list with one entry per
address. Site zero offers on A when that list
entry is true. The input supplies B exactly once.
Select both. The total is the bit at the first
witness. The ordinary policy that recognizes
total one now returns this bit. If the underlying
address is k and the list is x, this yields a
sample of x[k] with no numerical input k to the
reader program.

The assumptions include the actual raw line
contacts, terminal blank and drain, prepared
meter, table timing and RX policy. The conclusion
uses [Cadence.Sample](../../Pinwheel/Collective/CadenceReceiver.lean).
It includes capture and a [readback implication](../../Pinwheel/Collective/AddressExport.lean)
for a later valid release under the ledger
contract. The scheduled releases themselves are
checked in the packet tests. The theorem does
not prove a particular driver will issue them.
Local `flow-proof-332..333`, standard axioms.

For the two six-job cases instantiate the
logical calculation too. Keep the TX scripts and
physical comparison fixed. Within the continuing
one-thread verification, check the two first
witnesses, final bit and sample times from the
same program descriptions as the example.

### Check the complete repair

[Six.repair](../../Pinwheel/Collective/FlowReturnSix.lean)
instantiates the 63-device logical and guard
contracts. It computes the provider votes in
`Six.schedule` by kernel reduction. `Six.owned`
checks the turns. `Six.gap` and `Six.chosen_first`
prove the two addresses. `Six.repair` composes
the three calculations through the physical
adapter outputs to the last sample, without
address hypotheses.

| Event, in slow clocks after boot | Request absent | Request present |
| --- | ---: | ---: |
| Start of providers | 350 | 350 |
| Job strobe origin | 513 | 513 |
| Match for job | 537 | 561 |
| Crew strobe origin | 812 | 812 |
| Match for crew | 824 | 836 |
| Terminal edge | 882 | 878 |
| Permitted capture | 883–884 | 879–880 |
| Value | 1 | 0 |

The first origin after the providers is
350 + 12·8 + 4·7 + 14 + 5 + 12 + 8.
The directory lasts 11 slots before its blank.
The next origin is
513 + 12·12 + 4·11 + 14 + 5 + 12·7 + 8.
Each selected slot adds 12 times its index.
Both strobes are on time. Each pulse can be
up to eight ticks late. Spend one tick on
each return. The final table and marker have
their separate policy contract. Use
`lake build Pinwheel.Collective.FlowReturnSix`.
Local `flow-proof-334`, standard axioms.

The theorem quantifies over executions meeting
the starts and raw wiring contracts. A proof of
this implication, checking the assembly in the
compiler and replaying a bank through its public
pins are three separate pieces of evidence.
There is no theorem that the Python installer,
host trace or netlist refines these hypotheses.

### Costs outside the guard network

A controller that already has the entire input
can get this answer locally. In a general
six-job instance two triangular conflict tables
and request vectors cost 2·(15+6) bits, and
three seven-entry crew columns cost 21, for
63 payload bits before framing. If participants
can compute their own grants, send **two six-bit
masks**, take the first zero of their union and
address the crews with three bits. Each can
return one availability bit. A controller can
choose the first success. This comparison pays
for a decision between requests. Both are very
reasonable implementations with processors.

The three programs remove those intermediate
reads and the need to distribute computed grants
or addresses. They pay 1,675 TX bits on 63
ports even in the smallest tested chain, plus
image data and command overhead. All 379 commands
have fixed times. Scheduled transfers continue
while devices work. A single slow host port could
not realize the quoted wall times. The 28 signal
nets comprise 17 private contacts, three relay
buses and three strobes, two date lines, one meter
strobe and two policy readout lines. The adapter
output shares the receiving bus. Host links,
power, clocks and pull-ups are additional.

The index zero convention matters. Crew 3 is
fallback. The all-served row sets all ordinary
eligibility bits to zero and selects the same
fallback. That one-bit query cannot tell the
difference between no repair needed and none
available. A separate row or bit can preserve
this distinction if a caller needs it.

Both job pairs and all four follow-up controls
passed [pin replay](collective-dates.md#first-free-replay).
The two failures at the first join have different
diagnoses. Inspect the contact time **and** the
next votes. Only the data failure moves the match.

## Editing a program without losing the theorem

Start with [the problem](../../Pinwheel/Collective/FlowReturnProblem.lean).
It imports four other local files. None has a
hardware dependency. The job and crew use the same
[least witness](../../Pinwheel/Collective/FlowLeast.lean)
on the two [predicates](../../Pinwheel/Collective/FlowReturnQuery.lean).
The scheduled implementation below and the
[simultaneous implementation](../../Pinwheel/Collective/FlowQuietBaseline.lean)
now share these definitions directly.

[Parallel.joint](../../Pinwheel/Collective/FlowReturnParallel.lean)
covers **arbitrary** provider conflict graphs,
requests and common job count, including zero.
At the start each request gets its own state.
A full renewal marker keeps an inhibited state
inhibited. Within a job only the two current
sites can offer on their respective sides.
One early pulse can disable later left sites,
one late pulse can disable later right sites.
`Parallel.sweep` keeps the invariant for all
prefixes, using the greedy admission equation.
A blank is exactly a job with neither grant.

[Edit.agrees](../../Pinwheel/Collective/FlowReturnEdit.lean)
identifies the six-job graph actions of the
original proof. [Search](../../Pinwheel/Collective/FlowReturnSearch.lean)
computes first indices with sentinels. With the
same signal and guard hypotheses as before,
`Edit.vacancy` gives a seven-date **output**,
even while a or b varies. Plug that output
into either continuation in
[Specialize](../../Pinwheel/Collective/FlowReturnSpecialize.lean).

* `Edit.directory` sends it into the roster,
  whose four outgoing dates meet the input
  contract of `Edit.readCrew`. Terminal
  edge 878 + 4·v.
* `Edit.readJob` tests an already specialized
  seven-bit mask directly. Terminal edge
  615 + 4·v.

In both formulas v is `Edit.answer a b table mask`.
The table can have **any seven entries**.
A row names eligible crews by its low three bits.
Crew 3 is always eligible. Each physical sample
may follow the terminal edge by one or two ticks.
The two scripts take the first tick. The abstract
terminal difference is exactly 263. Compare
sample windows if tolerances differ.

To calculate a new outcome in Lean, build
`Pinwheel.Collective.FlowReturnSpecialize`.
Try a small file with `lake env lean FILE.lean`.

```lean
import Pinwheel.Collective.FlowReturnSpecialize
open Pinwheel.Collective.Flow.Return.Edit

example : outcome 0b110101 0b111110 0b0010 = (4,2,false) := by
  decide +kernel
```

The tuple uses zero-based job and crew numbers
and a Boolean result. A false prediction fails
to elaborate. This checks the calculation. The
separate `Offers` theorems connect that answer
to an execution satisfying their hypotheses.
They do not derive the digital interface or
the contacts from an analog device. Local
`show-proof-15..18`, standard axioms.

### Specialization measurement

[Decision](collective-showcase.md#can-we-afford-to-remove-a-lookup).
`show-fold-01` replayed both public specializations
against connected RTL in 8.2 seconds. Equal TX
packets on all 38 provider chips. The last
RELEASE can now occur sooner. The default query
asks about crew 1. That crew takes jobs 2 and 5
when they are the first vacancy. So the new
question is just `0b0100100`. The selected
address still comes only from the wires.

| Per cold trial | Separate directory | Public specialization |
| --- | ---: | ---: |
| Devices, fast + slow | 24 + 39 | 18 + 30 |
| Signal nets | 28 | 21 |
| Uploaded words | 144 | 109 |
| TX data bits | 1,675 | 1,186 |
| Commands including boot | 379 | 289 |
| Active port clocks | 92,993 | 70,913 |
| RX sample time, no / yes | 879 / 883 | 616 / 620 |
| Final release origin | 960 | 745 |
| Wall in slow clocks with boot | 2,690 | 2,467 |

Both prices allow independent host ports
and charge 981 slow clocks for common boot.
The simulation orders clock edges. It has
no calibrated wall time. A changed directory
or duty list needs a **new** specialization.
The uncombined version lets different crews
supply eligibility columns while keeping the
question at the reader. The specialization
saves one sequential lookup when those owners
can cooperate before launch. The same tradeoff
applies to privacy of inputs. This construction
provides no confidentiality against an observer.

### Which directory differences can survive?

Ask when we can change the table again without
changing the function, for a fixed mask and
then for every possible mask. Test reachability
of every job, including the sentinel. Try to
characterize the least information a static
summary of the directory must carry for these
two interfaces. Charge physical realization
separately. Use kernel proofs under the existing
one-thread limit and short finite checks under
the [interface budget](collective-showcase.md#short-path-to-test).

### Try another question

`--book 3067420` spells the seven default
eligibility rows in order. Each is one octal
digit, bit 0 for crew 0. The binary duty mask
is written with bit 0 on the right. Replace
the first six rows by 1, **leave the last
one zero** and ask about crew 3 only. This
preserves the equipment and the times of
every host command. It changes what the
computation is for. Any gap now calls crew 0.
Only complete coverage returns yes.

```sh
python3.12 -B scripts/demo-programs.py --repair 111111 111111 1000 --book 1111110
python3.12 -B scripts/demo-programs.py --repair 000001 000000 1000 --book 1111110
python3.12 -B scripts/demo-programs.py --repair 110101 111110 0010 --public
```

In the first two cases, `show-custom-02..03`
observed respectively (6,3,1) and (1,0,0).
The last command selects the shorter circuit
as in `show-fold-02`. It observes job 4, RX 0.
Crew 2 occurs only in the calculation there.
With all requests, last entry 4 and query
0100, `show-custom-01` returned (6,2,1).
All four `Check.lean` files passed after building
`Pinwheel.Collective.FlowReturnSpecialize`.
Use `lake env lean PATH/Check.lean`. Changing
the last answer to false in `Wrong.lean`
failed at `decide`, as required. Keep both
logs. `show-unit-04` ran 17 tests, including
all 128 predicates using only crew 0 and
fallback and all eight single rows against
the 16 possible masks. The [specialization](../../scripts/collective/flow_return.py)
needs no dynamic input or change of physical
instruction set.

### Is the reply time observable?

The information comparison counts fixed bits sent
by an observer of the **entire table**, before
learning either request. The decoder is free,
has both requests and may receive a question
later. No bound on time, physical wires, host
transactions, or separately held columns is
implied. Compare a fixed question with a choice
between two later questions and with all questions.
Also expose one tick of the adapter drive, then
its full address. Can an otherwise invisible
single edit change a wire? Ask the second default
job case about crew 1, and change its job 4 row
from 4 to 5. Replay the two arrangements and
a question that distinguishes the crews. Use
the same [short comparison limits](collective-showcase.md#short-path-to-test).
Preserve any differences on the pins as well
as equalities.

### What survives composition

A program can safely discard distinctions only
at a specified interface. Here is an exact rule.
Group two rows together when every allowed later
observation agrees. Suppose there are m groups,
n independently chosen rows, and every row can
be addressed. An exact fixed b-bit summary exists
**if and only if** mⁿ ≤ 2ᵇ.

For necessity, put any representative of each
group in each row. Distinct arrays differ
somewhere. Choose a request for that row and
an observation separating the two groups.
The same summary could not produce both answers.
For sufficiency, pack the entire array of group
numbers as one base-m integer. Decode a
representative at the selected address.
[Observe.capacity](../../Pinwheel/Collective/FlowReturnObserve.lean)
gives both directions for arbitrary input, row,
question and result types, including functions.

For repair, A requests the odd jobs in a prefix
and B the even ones. Neither has an internal
conflict. Prefix lengths 0 through 6 reach all
seven rows. [Edit.sufficient and Edit.uniform](../../Pinwheel/Collective/FlowReturnReach.lean)
give exact equivalences on the allowed six-bit
requests and seven three-bit rows. For a fixed
mask, compare the seven projected bits. For
all masks, compare the seven winning crew
indices. A fixed nonconstant mask realizes
every seven-bit function of this address.
Use an accepting row or a rejecting row at
each position. Every resulting predicate also
has an actual request on which to test each bit.

| Observation the summary must reproduce | Row groups | Minimum bits |
| --- | ---: | ---: |
| Constant yes or constant no | 1 | 0 |
| One other fixed duty question | 2 | 7 |
| Later choice of asking about crew 0 or 1 | 3 | 12 |
| Ask about 1 and observe output enable at 817 | 3 | 12 |
| Any later mask | 4 | 14 |
| Any one fixed mask and the winning date | 4 | 14 |

[Edit.twoQuestions](../../Pinwheel/Collective/FlowReturnWidth.lean)
uses 2¹¹ < 3⁷ ≤ 2¹². Joint packing saves two
bits over giving every ternary row two bits.
[Edit.heard](../../Pinwheel/Collective/FlowReturnHear.lean)
connects the timing observation to actual Ready
state under the directory contract. Inspect
the outgoing adapter at 817 + 12i. Its enable
is exactly the indicator that crew i was
selected. This is five clocks after the raw
match, one before the receiving wire sees the
reply. The result already follows from
`Delivers`, by asking how a silent program with
both markers would see each slot at offset 6.
So an interface that really can feed another
stage exposes information a terminal bit can
hide. None of these counts claims a matching
number of physical clocks or a lower bound on
interactive protocols.

### See the bit that disappears

Use `--repair 110101 111110 0010` with
`--book 3067420`, then `--book 3067520`.
With vacancy 4 the second roster also lets
crew 0 volunteer there. Only bit 36 in the
EXCHANGE64 on port 38 at local tick 933 and
the corresponding CRC change. The reply moves
from crew 2 to crew 0. Match 836 becomes 812.
The terminal bit stays 0 at 879. In fact for
**every** pair of requests the final answer
is unchanged, by `Edit.invisible`. A later
reader free to ask 0001 can distinguish the
programs at this same vacancy. Now it gets
0 at 879 versus 1 at 883.

Use `--public` with the original question.
The two summaries are both 0100100. The two
complete 48-chip stimuli and pin files matched
byte for byte. Both returned 0 at 616.

Lean builds and standard axiom checks in
`show-proof-19..22`. The local connected
RTL comparisons use `show-path-03`,
`show-fold-02`, `show-heard-01..05`.
`show-display-04` also checked the plotted
traces. The proof of indistinguishability is
about the stated observations. Equality of
whole files was measured for the two shorter
runs only.

### What if even scheduled service is too much?

Try [a second lowering](collective-quiet.md)
of the same six jobs, directory and membership
question. Keep the three-stage semantics and
private requests. Use one clock, simultaneous
launch and no exchanges during the computation.
Test whether the **relative** time of a second
reply can preserve both addresses. Compare to
the modular installation above.
