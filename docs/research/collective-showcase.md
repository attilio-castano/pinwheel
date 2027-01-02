# Provable programmability

## The demonstration to build

The competition chip stays fixed. The programs,
data and connections are the experiment. Can a
visitor edit a program, follow an edge from the
circuit to the answer and find out which claims
are actually checked? Use a short route with
working examples, no hosted service, no change to
the entry or the candidate. All work stays on
`codex/collective-protocols` for review.

1. **Speak.** Keep the [entry's one-device
   sequence](../jane-street-8x4-entry.md#try-the-examples).
   Change a sensor read. Look for a second read
   that can expose a mistake the first one hides.
2. **Cooperate.** Follow a [date](collective-dates.md)
   into a [job and a repair crew](collective-return.md).
   Charge each upload, each kind of wire and all
   continuing service. Include at least one
   wrong answer due to timing. Distinguish an idle
   host from one running an unchanging schedule.
3. **Survive.** Answer the seven-device question at
   the end of `main:docs/pinwheel-fabrics.md`
   (local main `6d0c2b3b`). Start from the suggested
   two banks of three and four. Attempt to break
   it before trusting it. The common clock,
   simultaneous launch and digital pull-ups are
   part of the question. Account for the actual
   guard sample, a fault's changing actions on
   every clock, the last honest decision and what
   a reader can learn after that deadline.

One fault may independently sink or release each
of its own connected outputs on any clock. There
is no driving high, clock interference or change
of connections. Each honest chip knows only its
own bit and program. There must be a common
decision including on split votes, and unanimity
of honest proposals must force that bit. After
launch there is no host service, external voter
or trusted participant. A later read may inspect
the result. It may not choose it. Keep this
specification distinct from either two times on
a shared wire or the earlier quorum certificates.

Preserve prior research and controls. Start after
the [current verification](collective-dates.md#comparison-to-finish-the-first-free-tests).
Use the [existing local limits](collective-language.md#comparison-contract).
Retain fresh attempts. Separate mathematical
proofs, executed checks on digital models and
the physical assumptions needed on a board.
Record further comparison decisions here.

## Seven-device comparison

Use one output per participant on its own bank,
A into input 0 and B into input 1 on everyone.
Disconnect all other outputs from voting.
Give honest devices two words, START count 1,
no TX or RX and idle released. First test eight
LOW clocks and drive through HIGH as proposed.
Check the unrestricted clock-by-clock fault by
proof and all seven choices of fault, 64 honest
assignments and both sampled actions by enumeration.
Include 128 good runs. Require the same logical
predicate as the corresponding Flow slot. Try
a second contact time on a single wire, a
participant on both nets, a singleton bank,
a fault that acts only for one clock, a
displaced sample and a longer guard budget.
Ask whether feedback makes one shared line
sufficient, or an always successful status plus
RX on one pin sufficient on these two banks.
Try to expose success on a disconnected probe
with the existing rows. Charge any change.

Use Ready execution and proofs about observations
under the ideal wiring. Treat transport separately.
For the first comparison use one proof thread,
Std only and up to 10,000 short digital traces
of at most 2,500 ticks for logic and Python
checks. Keep local evidence under fresh
`build/collective/show-*` attempts. Define pin
replays after deriving the deadlines. Require
a fixed decision with idle host pins after the
START request. A later inspection must validate
the transfer tag and distinguish a protocol
error from an accepted read of a timeout.
No change to the candidate. Use the judging
[guidance](https://blog.janestreet.com/protocol-emulator-asic-competition/)
on flexibility and evidence to keep an edit
and its explanation on the short path.

## A decision in two words

Call the START acceptance edge zero. Read state
just **before** each numbered edge. Program
the ballot as [one guarded stream](../../Pinwheel/Collective/SevenWord.lean)
and HALT. On output 0 a yes sinks in both
phases. A no releases. The guard tests both
bits for zero exactly once. The assembler
budget is 1. Lean uses the predecessor 0 in
`.misses 0`. The HOLD on the bank depends on
the proposal alone up to and including the
common sample.

| Edge | Eight LOW clocks | With L LOW clocks |
| --- | ---: | ---: |
| Begin driving | 2 | 2 |
| Sample physical inputs | 9 | L + 1 |
| Test the second sampler | 11 | L + 3 |
| No retained | 12 | L + 4 |
| Yes returns to LOW | 13 | L + 5 |
| Yes retained | 14 | L + 6 |

So L = 1 works with ideal wires. L = 8 allows
up to seven ticks to propagate a stable honest
proposal. The adversary can change at every
edge. It still needs a **common observation**.
An equal late observation of one earlier faulty
bit can be treated as the adversary's choice.
Different arrivals at honest receivers are a
different problem.

[Start.record](../../Pinwheel/Collective/SevenRecord.lean)
covers every permitted L and arbitrary raw inputs
from an accepted START through the deadline and
until inspection, assuming runtime and no RELEASE.
`Local.read` connects the phase to the Ready
engine status. No is FAULT. Yes is COMPLETED.
Both are retained, nonbusy and idle. Only the
former kept pc 0 and one remaining cell.
No requires a normal, accepted status response
from this program. A CRC error, a rejected
command or absence of a response never means no.

**A private witness for free in instruction
space.** Also sink output 1 during LOW. HIGH
begins regardless of success, so using it to
indicate yes would lie. Instead, the transition
back to LOW just before fetching HALT emits
one more tick on a yes. The timeout goes
straight to idle. This costs one optional
probe pad per device, zero rows or cycles.
`Start.probe` proves the distinguishing sample.
Disconnect these pads from both buses.
Local `show-proof-01..02` including the four
literal images and the HALT word. Only the
standard axioms. Transport, interconnection
and propagation are separate checks.

## Close the two wires

Start with [Election.solve](../../Pinwheel/Collective/SevenClosed.lean).
The whole environment is the seven bits, the optional
fault location and its arbitrary sequence of
sink/release actions, plus the choice of timing
and probes. The construction feeds the two wires
back into seven actual Ready step functions,
starting from free engines with the image in
place, generation 1 and START count 1. All later
engine commands are idle. Each tick uses a single
pre-edge snapshot. The dummy state of a faulty
engine is ignored. With eight LOW clocks, **only
action 9 can matter**. From 14 onward all honest
devices store the same result, including on split
votes. The theorem assumes no program loading,
host frontend or electrical model in its loop.
There is a proof of the premises, including the
feedback law, for this whole construction.

The [network theorem](../../Pinwheel/Collective/SevenNetwork.lean)
is more general. It allows any Ready queue depth,
any start edge, and separately delayed honest taps,
including the device's own. A pre-edge sample
from the allowed interval can only see the
proposal. The effective faulty bit still has to
be common. Agreement follows from common input
and identical guard logic. Sending different
proposals, marking different local probes and
inspecting at different times are all fine.

[Criterion](../../Pinwheel/Collective/SevenSplit.lean)
gives the exact condition **for this particular
predicate and direct drives**. Each bank needs
an honest driver, and some bank must be entirely
honest. For necessity try unanimous yes with
all bad drivers released, then unanimous no
with every bad driver sinking. These two tests
also suffice. Thus the 3 + 4 wiring even tolerates
any two faults confined to one bank. One on
each bank can force yes. The construction does
not count votes. Two yeses in opposite banks
beat five noes, four yeses in bank B alone lose.

Local `show-proof-03..05`. Ready model, standard
axioms. No statement here about a desynchronized
receiver, a high driver or a miswired pad.

## Why bother with a terminal predicate?

[Clamp the only voting wire](../../Pinwheel/Collective/SevenClamp.lean).
It now carries a constant trace, even with
feedback and unlimited local history. On that
trace an honest receiver knows only its program,
identity, and own input. Unanimity forces its
own bit for each value. Put two different honest
inputs in the same run. Agreement fails.
`oneWire` proves the last step for arbitrary
local functions. This lower bound assumes two
remaining honest devices, a driver able to
hold the single communication channel low, no
other observation of peers and deterministic
decisions. A clock is allowed. A second path
through a host or an uncoupled side wire would
change the model.

Now keep **both** wires. Could every device
complete normally and leave the decision in RX?
With the present two banks and a single input
lane fixed throughout each local stream, no.
Allow any deterministic local algorithm, even
vary the choice of lane and RX width with identity
and proposal. Let the device use both inputs to
choose the capture times. Allow arbitrary decoding
of the retained bits.

1. Clamp A with device 3. Device 1 cannot use
   A alone for its terminal record, for either
   own input. If it did, the record would be
   all zero. Start with all honest devices giving
   that input. Now keep just 1's proposal and
   reverse the others. By comparing with
   unanimity on the **opposite** bit, an honest B
   device must decide that opposite bit. It
   cannot see any effect of 1 through the clamp.
   This remains true by induction with feedback.
2. The same reasoning forces device 2 to choose
   B as well. Clamp B with device 4. Give 1 and
   2 different proposals. The all-zero records
   now force opposite decisions.

[Strategy.noRX](../../Pinwheel/Collective/SevenRX.lean)
makes the fixed-width observation assumption
explicit, including the empty record. This is
a result about **what can remain visible**.
It excludes variable counts, two independently
captured lanes, timestamps and the terminal
outcome itself. It says nothing about other
wirings or a decoder with those extra inputs.
It explains the significance of a retained
guard outcome. The timeout overload is real.
It would be easy to misinterpret with a host
API that throws on any device fault. Outside
this experiment do not turn a fault into a
vote. Local `show-proof-06..07`, standard axioms.

A small architectural experiment for another
design would be to store the result of a masked
comparison as a normal RX bit at LOW expiry.
That needs both lanes at the predicate and a
route from its output into the existing receive
path. The comparison already exists. With that
mode and a fixed capture time both answers could
finish cleanly, and a stream could record many
decisions. No area, clock or implementation claim.

## Direct digital check

The existing [runner](../../scripts/check-collective.py)
regenerates the network in Lean, then replays
each chip with the sampled inputs and checks
all contacts. Keep its receipts. For a shorter
independent path, instantiate the unchanged
public top once per device in one simulator.
Supply the host scripts, clock dividers, wires,
integer delays and, if selected, a replacement
for the faulty drive. No intermediate decisions,
internal nodes, traces or expected raw inputs
as stimulus. Reuse the release's source hashes,
compiler and wire format. Reconstruct each
pre-edge contact separately in Python. Require
identity with the older full public traces for
the two 63-device repair cases.

First pilot seven-device networks against RTL.
Check the original and probe images, valid
START, idle host through the result, all
samples, asserted and released drives,
BUSY deadlines, repeated inspection, RELEASE,
and changing adversarial drives. Try delays,
different guard budgets and a displaced sample.
Require counterexamples where predicted. Limit
a pilot to 40 cases or 500,000 chip edges per
model. Then trial the 63-device RTL pair under
the same limit. Skip instantiating 63 gate
netlists together. Stop on memory pressure,
simulator warnings about undriven inputs or
a discrepancy. Allow one local Icarus process
to start. Give each pilot up to ten minutes.
Use fresh `show-*` names. Decide on breadth
and timing for comparison with guard-03 once
costs are known. Do not change running code
during a replay.

### Pilot results

* `show-seven-logic-01` checked all 1,024 cases.
  There are 105 positive results among the 128
  assignments, 735 among 896 fault cases.
  The [fixed slot](../../scripts/collective/seven.py)
  uses the active set as the free speakers.
  Only its ideal predicate is being compared.
* `show-direct-01` compared the public snapshots
  and status packets. `02` then checked eleven
  connected RTL cases. The timeout flags were
  13 (valid, retained, fault), success 5 (valid,
  retained). START returned 3 (valid, busy).
  Two EXCHANGE0 reads and RELEASE were accepted,
  all tagged 65537. An idle host through the
  decision is built into the standard START gap.
* A fault on 1, a single honest yes from 4.
  A pulse on 9 gives yes. Pulses on 8 or 10 give
  no. Allow **two** tests and 10 gives yes at
  15. Delay the pulse on 9 by one tick at 7
  alone and five honest devices return yes,
  one no. In `show-direct-02` the simulator copied
  the bad contribution onto both lines. This
  manufactures yes from all honest no. Such a
  copy requires isolation to leave the remaining
  drivers separate. A [passive short](collective-review.md#a-wiring-check-before-simulation)
  also carries **honest** drives both ways.
  At L = 8
  eight ticks of delay on all taps lose even
  seven yeses. Seven ticks on the honest taps
  still worked with one fault released.
* `show-direct-03` stopped while constructing
  the first 63-chip stimulus. The harness assumed
  all idle masks zero. Some programs really sink
  in idle. Send the actual mask at COMMIT.
  Check released **boot** and check the active
  and retained part separately. With this change
  `04` completed the pair in 13.10 seconds.
  Every byte in all 126 port histories matched
  both earlier models. The two interleaved trace
  digests matched the source as well.
* Clear the history of the external delay lines
  at cold reset, to keep separate trials separate.
  `05` compiled seven copies of guard-03 once
  and simulated the seven common-topology cases
  above, 84,378 chip edges. The entire input and
  observation files agreed with RTL in `02`.
  245.95 seconds, about 3.2 GiB maximum child
  resident size. Zero-delay cells. No inference
  about board timing or independent clock phases.
* Keep the local logs, generated benches, control
  and observation files including the stopped
  attempt. `show-unit-01` passed the first five
  portable checks including mutations to readback.

## Coverage experiment

Directly connect seven RTL chips for each of
the 1,024 cases with L = 8, private probe and
both constant adversary actions. Use cold resets
and no other change between trials. Try to
cover the resulting **complete per-chip records**
with eight directly wired gate trials. Include
both single-bank and mixed masks and each
clamp with and without activity on the other
bank. Use exact byte comparison including all
inputs and outputs from reset to RELEASE. Count
what was really run and what was covered by
repeated local histories. Require full accounting
of every observation. This can work because the
hardware has no route to learn the other six
images except through the public contacts.

Allow 13 million connected RTL chip edges in
batches, up to 240,000 gate edges for coverage
and selected controls, one simulator at a time,
20 CPU minutes per partition. Stop on a missing
record, mismatch, undriven model or memory
pressure. Keep the [previous limits](#direct-digital-check)
for new pilots. Do not touch running inputs.
No need for a gate model on the short route.

### A second question while those checks run

Can we use **one identical image on all seven
devices** and change only each START count?
Try one cell for yes and two for no. Sink in
the last cell only. If the first guard passes,
a participant with two cells will test again.
The fault might now withdraw the vote that
made the first test succeed. Try to sustain a
common answer with a short tail program.
Also test whether a new listener can recover
that decision on the original two wires,
without learning any proposals or trusting one
voter. Include a failing short LOW, an abrupt
withdrawal by the only initial sink in one bank,
a missing tail and late honest drives.

Keep this separate from the two-word proof and
coverage study. Use one concurrent Lean thread.
Apply the pilot limits to a small set of direct
checks afterwards. Preserve all prior programs.
If this works, compare storage, uploads,
duration, decisions and delay tolerance at the
two different contacts. Include a control that
reuses a resident image with no intervening
COMMIT. A pulse on a voting bus has to be
accounted for even if it is only for one tick.

### All 1,024 connected elections

Run [check-seven](../../scripts/check-seven.py)
with `python3.12 -B scripts/check-seven.py --tag FRESH`.
For the local gates add the same verified netlist
and model arguments as the [first-free comparison](collective-dates.md#first-free-replay).
The new checker shares the existing runner's
input checks. `show-tools-01` also exercised
the earlier XOR replay with those shared helpers.

`show-cover-01` at clean `68735561` passed in 466.892
seconds. 1,024 connected RTL cases, 840 yes and
184 no, 12,343,296 chip edges. The digest over the
ordered sequence of network trace digests is
`f35ca76711dc444a0739038f907eb9a1d98634717001faa088654ffe9af62e76`.
Eight connected guard-03 cases, 96,432 chip edges.
Controls, observations and reports of those eight
networks agree byte for byte with RTL.

Why do eight suffice for the **local histories
in this corpus**? Without a clamp there are four
bank patterns. With a clamp there are two ways
to choose the low bank and two choices for the
other bank. These are eight different raw traces
because the clamp persists before and after the
ballot. Within each, a chip uploads one of two
images. When both banks stay high only the no
image occurs in this enumeration. That leaves
15 different local records. They all occur.
The checker compares **bytes**, including the
program upload, private probe, each clock of
the two inputs and the retained reads, to
cover all 7,168 records. One connected run per
distinct common raw trajectory is minimal among
these complete cases. The eight do not stand
for 1,024 gate network executions.

In each single-fault case the bad driver's
nominal image is no, its physical bank
contribution replaced during the run. The
untrusted chip's internal receipt never enters
the agreement check. Only the adversary's
two constant actions are enumerated in this
corpus. The [proof](../../Pinwheel/Collective/SevenClosed.lean)
and pulse controls address changes with time.
Keep the local `passed.json`, `rtl/cover.json`,
all models and batches.

The [shared program](collective-echo.md)
asks what happens when the same interaction
must now drive another one.

## Editing the three acts

Use local HTML with no network, install or
background process. Favor a few editable program
arguments, a circuit, a movable timing cursor
and a way to replay **the current edit**. Show
the real words or input payload. Use the
entry's existing colors, type and mark, keep
the entry and the published path untouched.
Keep the displayed model small enough to check
directly against the Python programs. Do not
invent timestamps when only logical results
are available. State the origin of each time
axis and which results are digital observations.

* Keep the fixed four-image sequence and the
  existing HX711 peer. Let a visitor change
  the number of selection pulses and low time.
  Check the following read. Sample short public
  trace excerpts for the four protocols.
* Offer both provider masks and a membership
  test of the selected crew, subject to checking
  the fixed host budget. Start with the exact
  [proved pair](collective-return.md). Compare
  first-free scheduling with the independent
  greedy algorithm and let someone see what
  reaching the sentinel means.
* Start from a split vote, let the visitor
  edit the fault trace, and give them the
  original two words as well as the shared
  three. Keep the fault waveform **fixed**
  across a pair of LOW times, so changing just
  one parameter can cause or avert a split.
  Include both limits of the argument.

For the first version allow up to 200,000
chip edges per model per small peripheral
comparison. Keep the [pilot budgets](#direct-digital-check)
for the independent networks. One local
workload. Use fresh names, standard Python,
Icarus with the verified source files and
existing local browser tooling. Use a fixed
input enumeration for cross-checks, with
the [language bounds](collective-language.md#comparison-contract).
Decide larger final replays separately. Preserve
failed and out-of-contract examples. No board,
public site, hosted CI or submission.

### Interface pilot

`show-speak-01` verified the fixed sequence in
one RTL process. The trace digest is the one
in the [entry driver](../../scripts/demo-entry.py).
Its 22,323 edges include 9, 7, 4 and 13 word
programs. `show-extract-01..02` identifies
short windows around the UART start, stretched
stop of I²C, start of SPI data and end of the
JTAG shift. For edge k use the raw inputs at k
and the outputs and enables **after k−1**.
The sensor comparison also passed B32 at 4,
A64 at 1 and 256, and A128 at 8 clocks low.
The stream's five programmed first-phase ticks
give six observed high clocks. The suffix alone
has high widths [5], [8,3] or [8,8,3]. The latter
two use gaps of four within the suffix.

`show-costs-01` printed the two matches,
then tried to read a decoded data field from
an unparsed request. `02` checked the logical
packets instead. For the six-job edit the
first EXCHANGE64 of port 2 at local fast tick
607 changes from `9cf3e73cf3cfffff` to
`bcf3e73cf3cfffff`. This includes 64 logical
data bits only. Test complete packets with
their different CRCs. In all seven probes
the jobs, question and result can change on
the fixed wiring, clock plan and images.

### Short path to test

Use real programs, the verifier for uploaded
images, the [direct connected simulator](../../scripts/collective/parallel.py)
and the existing independent per-device
checks. Keep a default path with the four
peripherals, an edited sensor, the repair pair
and a few elections. Allow an individual edit
to be replayed without that suite or any
commercial tools or physical data. Retain
the eight-clock pulse experiment. Also fix
the adversary at clocks 2 and 3 in both of
the shortest shared programs. Allow L from
1 through 12, a missing tail, delaying honest
taps and a one-clock displacement at one
receiver. Let the pulses show exactly where
the proof stops applying. Use the original
one-vote comparison in its own mode.

Budget each short local run as up to 1M chip
edges and ten minutes of Icarus at a time,
one workload and fresh tags. Use the same
bound for a small grid of sensor programs.
Keep any 63-way gate comparisons in the
prior partitioned verifier. Check all request
masks against greedy admission, and exercise
each final question. Seek a theorem uniform
in the editable requests and policy. Check the
browser computations against the installer,
guard calculations and selected RTL pins,
retaining distinctions among these. Use
[the existing finite limits](collective-language.md#comparison-contract)
on each independent check. Test both wide and
narrow screens without internet. One proof
thread can proceed alongside. Checkpoint the
judge's path separately from the full branch.

### One command

With Icarus on PATH run
`python3.12 -B scripts/demo-programs.py`.
See [the programs](../../scripts/collective/showcase.py)
and [the driver](../../scripts/demo-programs.py).
Default output is a fresh `build/collective/demo-*`.
Use `--tag` for a chosen new name. The first
`show-path-01` pilot took 17.4 s, about 45 MiB.
One fixed sequence, two pairs of sensor reads,
two connected 63-chip runs with both earlier
trace identities and six ballot trials. No gate
files needed. For instance, isolate the split
in `show-edit-01` with

```sh
python3.12 -B scripts/demo-programs.py --vote 0000111 --fault 4 --wave 0011 --low 1 --listen
```

Only 5–7 and the listener use the second
contact, although every device has inputs
at that edge. Their (0,1) on edge 6 leads to
the no record. 1–3 keep yes. With `--low 2`
the same fault leaves B before the second
test. This time the honest no voters take over
in time. The result also holds in the primary
seven-chip example with no listener present.
`show-unit-03` passed five portable comparisons,
including correspondence to the prior installers
and checks against retimed frames.
`show-costs-03` compared six mask triples.

`show-sensor-01` loaded all 24 combinations of
three suffixes and gaps 1 through 8, each
followed by a fresh copy of A128. A single
RTL instance saw 48 generations over 178,532
clocks. Each recorded width, ready delay,
first value and second label matched, including
the extra clocks of the gain selection. The
digital peer uses 4,096 ticks as an artificial
delay before the second read. Do not infer a
conversion rate or analog value from these tests.

### Can we afford to remove a lookup?

Keep the independent requests private. Compare
two different assumptions on the fixed directory
and final question. When they are public and
known together, specialize the final question
to each job at compile time. Keep the *same*
vacancy wire. No access to proposals or votes
during compilation. Compare the result for
every job, the final timing, provider payloads,
devices, host service and wiring. The compiler
does not have this information if each crew can
change its own eligibility at launch. In that
case keep the two stage-to-stage replies.

Try to prove this reduction for any seven
rows and any four-bit acceptance mask, under
the separate allocation and wiring contracts.
Use the short path limits. Test the two edits
in direct RTL with the same maximum delays,
including the return to the receiving network.
Enumerate the finite cases by independent
questions on each reachable row. Check each
join against the grant, eligibility and final
membership oracle. Keep the measurement as a
comparison, with a route through the full
program for the demonstration.

The first uniform request check at `682a40d8`,
`show-masks-01`, compared all 4,096 pairs at
fixed membership 0010. The greedy oracle,
Flow and the timed model agree. Every edit
has the same images, wires, budget and times.
Each left bit changed acts on bit 61 of its own
port's first EXCHANGE64, each right on bit 60.
For job indices 0 through 6 the first vacancy
counts are 1,024, 1,280, 576, 464, 480, 156 and
116 respectively. The last count has no vacancy.
4,308 site ticks per instance, 94.66 CPU seconds.
Save the raw comparison file and log. This is
a finite software calculation.

## What the page displays

The four short [peripheral excerpts](../programmability/model.js)
record the initial levels and clock offsets of
transitions extracted in `show-extract-03`.
The other displays are calculations, including
the intentionally late and shortened cases.
`show-readback-01` identified the two raw inputs
of the final RX device, its clock and its release.
The lookup diagrams show each adapter's drive
enable and the wire including its **delayed**
contribution. A 1 on OE means a low drive here.

Use [check-program-display](../../scripts/check-program-display.py)
with Node on PATH to compare a page calculation
to a fresh local replay. Supply the printed
directory. Check the whole sensor grid separately.

```sh
python3.12 -B scripts/demo-programs.py --tag DEMO
python3.12 -B scripts/check-program-display.py build/collective/DEMO --sensor-grid GRID
```

`show-path-02` took 15.7 s on this machine.
`show-display-01` compared it and five selected
edits from `show-fold-02`, `show-custom-01..03`
and `show-edit-01`. Header words, sequence
excerpts, widths, first and second match times,
date lines, adapter drives, bus, meter, RX,
bank samples, proposals, probes and honest
deadlines are checked where relevant.
`show-sensor-02` added public-pin recording.
`show-display-02` and `show-sensor-03` passed
the displayed PD_SCK and DOUT levels on all
24 trials. The grid digest at 178,532 edges is
`0adf9ad04cc5268347daeee832cab6543f4f9225422813d54fb4d2f7abceb0b7`.
The page itself never invokes Icarus. Checking
the whole grid is a finite digital comparison.
No board timing, analog measurement or theorem
about JavaScript follows.

### An editable path

Open [the three experiments](../programmability/index.html)
as local files. Try **A64**, **Flip A job 2**,
then **Try 1 clock**. Change the gold inputs in
place. Step the clock with the arrow keys or
choose a contact under the trace. The command
below each circuit replays that edit. The
page needs no server, JavaScript dependencies
or connection. To rerun the optional browser
check, with Playwright and its Chromium installed,
run `node scripts/test-programs.cjs` or append
a fresh directory name to save the views.

`show-prices-01` counted service in each
slice of the continuous peripheral run. UART,
I²C, SPI and JTAG use 14, 42, 12 and 22
commands respectively, including 33 writes in
total. For an edited sensor pair let i be 0,
1, 2 for A128, B32, A64 respectively and e be 1
when the gap is at least seven clocks, else 0.
Counting from the first load, the 24 pairs
take 8 + i words, 29 + i + e commands and
7,122 + 245i + 246e clocks apiece in the
test fixture, excluding initial reset.

`show-browser-01` first hit the sandbox's
Chromium launch restriction. With a local
headless browser the phone view exposed
missing separators in the directory tuple.
`show-browser-02..03` checked offline use,
no page errors, edits, trace navigation, replay
arguments and layout from 320 to 1,360 px.
The final run parsed 19 displayed Python
excerpts. This tests the interface separately
from the digital comparisons above.

### From a browser edit to Python

Keep the short commands. Also make it possible
to take the actual lines displayed in the page,
with their imports, fixtures and checks, into
a Python file. Use the same assemblers, host,
pin simulator and peer models. No code evaluated
in the page. Compare the continuous four-image
program with the complete recorded pins. For
the sensor, inspect both returned numbers.
For networks, check the resulting pin histories
independently of the displayed answers.
Use fresh `bench-*` paths and the same small
limits. Separate the copy of the program for
exploration from the full regression checks.

`show-display-03` passed seven more edits on
the short path. `show-remove-01` removed the
pulse at L = 2. `show-slip-01` displaced one
receiver and split the honest answer 5 to 1.
`show-slide-01` and `show-slow-01` included
five clocks of honest delay. `show-cover-row-01..02`
changed the final row, question and coverage.
`show-edit-02` asked for A64 with eight low
clocks. These are digital pin results for the
displayed cases, including the intentional
counterexamples.

Expand **Take this program into Python** below
a replay command. Save the result outside
the checkout. With Icarus and Python 3.12, run
`PYTHONPATH=scripts python3.12 -B /path/to/trial.py`
from the root. [The bench](../../scripts/collective/bench.py)
supplies devices and peers. To turn a repair
example into a different protocol, replace the
oracle as well as the program. Keep the raw
`pins` call independent of the oracle.

* `show-browser-04` saved 19 excerpts in complete
  files and flagged a hidden button label. After
  an explicit label `05` passed including those
  files. The two sets are identical, with 14
  distinct files. `show-export-01..02` executed
  all 14. `03` matched all eleven network digests
  and both sensor results. The four changes of
  personality reproduced every byte of
  `show-path-02/speak.bin`.
* `show-export-04` found an output enable
  difference when comparing the standalone
  sensor against the continuous grid. The line
  is **released** from cold and **driven low**
  on a reload, until the new program takes over.
  The fixture attaches the peer after the load.
  Provide a defined low externally during release.
  `05..06` isolated all differences in busy,
  levels, enables, wires, known bits and raw
  inputs to the first 1,560 or 1,805 clocks
  after reset, ending before the first pulse.
  The standalone programs add two initialization
  clocks to the table above. See the local
  `show-export-06/run.log` for the per-program
  `bench-*` directories. Keep the failed
  comparisons with the passing ones.

## A normal return value

After the [three-probe comparison](collective-dial.md)
return to the question of the timeout. Test
whether changing the wiring could give all
seven honest devices an ordinary receive word.
The [scope and comparisons](collective-record.md)
keep this separate from the working solution.

## Edit the seven programs

Keep the three main experiments. For a second
look at Survive, turn [the price of a second
use](collective-aperture.md#the-price-of-a-second-use)
into an editable program. Keep L = 8 and an
eighth, silent listener. Make the **failure**
a result the editor can find. A visitor chooses
a role per voter, sees the cost and can try a
witness of disagreement or a lost handoff.
Include the converse case when no such witness
exists. Compare those statements about all
votes with individual traces.

Before calling it checked, try to close the
remaining gap from the two-contact theorem
to installed Ready programs. Include the
listener, the idle-low assignment, arbitrary
per-tick fault and one common launch. Count
the commands and how long the wires are used.
Bind editable examples to Lean, the Python
assembler and public-pin replay. Keep the
[hypothetical receive
change](collective-record.md#route-the-comparison-into-rx)
out of the experiment on the actual chip.

Use [the same comparison limits](collective-language.md#comparison-contract)
in fresh `handoff-*`, `record-proof-*` or
`show-*` attempts. For short public-pin
comparisons keep the one million chip edge
limit per run. Start from the mixed-role
gate trials already in `echo-cost-pins-01`.
Use the browser on local files only. Keep
negative controls and any disagreements.

### One proposal makes the difference

```sh
python3.12 -B scripts/demo-programs.py --relay 0011011 0000000
python3.12 -B scripts/demo-programs.py --relay 0011010 0000001
python3.12 -B scripts/demo-programs.py --relay 0001011 0000000
```

Pulse and idle-low masks in that order, voter 1
on the right. A zero in both means release.
The [challenge](../../scripts/collective/relay.py)
chooses one fault, one constant action and two
sets of START counts differing at one voter.
The upload and the scheduled command times
stay fixed. Sequence fields, transfer tags and
checksums also reflect reuse. Read each device
twice, RELEASE, launch the second vote without
reset. Both runs include a passive listener.
Treat its report as separate from honest votes.

| Pulse, idle | Voter words | Voters on second vote | Listener before, after |
|---|---:|---|---|
| 27, 0 | 18 | 111−111 | 0, 1 |
| 26, 1 | 17 | 111−111 | 1, 1 |
| 11, 0 | 17 | 100−111 | 0, 0 |

In the middle row a unanimous no still
records **yes at the listener**. Turn the
idle sink into a pulse to fix this. On the
last row restore a second helper on bank B.
The circuit has no central voter. The search
for a revealing test happens *before* launch.

The replay writes `Check.lean` to the printed
directory. Build `Pinwheel.Collective.SevenPair`
and run `lake --no-cache env lean PATH/Check.lean`.
[SevenCheck](../../Pinwheel/Collective/SevenCheck.lean)
relates the quoted observations, status and
times to [the machine](collective-aperture.md#close-the-gap-to-the-machine).
[SevenPair](../../Pinwheel/Collective/SevenPair.lean)
now checks the two votes on the same installed
programs across RELEASE. The [restart
rule](collective-aperture.md#a-rule-for-restarting-a-circuit)
explains why that step requires a proof. The
public pin replay checks actual loading, wiring,
serial receipts and uninterrupted reuse on RTL.

* `record-proof-44..46`, joint axiom check in
  `46`. Pilot `show-relay-01..02`, then
  `handoff-edit-01` with `show-relay-03..07`.
  All five final replays and edit checks passed.
  `handoff-negative-01` deliberately changed the
  handoff guarantee, cost, idle enable, second
  pair and listener decision. Lean rejected all
  five claims as false.
* [Three portable tests](../../test/test_collective_forward.py)
  in `handoff-find-01` include all 2,187 role
  allocations, checking the two-vote witness
  against the exhaustive classification and
  the suggested repair against all 18 solutions
  with minimum total words. Minimize the number
  of **voters whose role changes** among those
  18. This objective differs from time or a
  charge for rewriting individual words.
* `handoff-rtl-01` used 116,160 chip edges in
  ten votes for the three rows above, the
  other weak bank and all idle. Repeat this set
  with `scripts/check-seven.py --relay --tag FRESH`
  and the [verified gate inputs](#direct-digital-check).
  Compare every public record. Allow at most
  120,000 chip edges per model and ten minutes
  in the existing runner. Keep all failures.

* `handoff-pins-01` at `cdf27040` took 314.82 s.
  Same 116,160 chip edges in each model. The
  result matched the pilot exactly. Both full
  pin files have SHA-256
  `f2ce93119da6b9bd83c93aca1636b8ae6dd83ccfeaffad4dd9f373e0d150a157`.
  This includes idle drive between votes,
  the mistaken listener and both splits.

### Try the edit offline

Open [Pass it on](../programmability/index.html#relay).
Select **After**, then **Save one word**.
At tick 20 both banks are low even before
voter 1 changes its vote. Switch between
the two trials at the same cursor. **Repair**
puts the pulse back. **Break agreement** drops
the second helper on bank B. Follow the voters
to **Stored**. The final honest records now
disagree. The masks are editable throughout.

* `show-display-09` compared the five edits
  against `show-relay-03..07` with the
  [display checker](../../scripts/check-program-display.py).
  This checks the loaded words, fault action,
  raw samples at every chip, each honest drive,
  both drawn buses and all honest retention
  times through the displayed interval of both
  votes. Also passed the earlier quiet, three
  probe and scheduled paths.
* Offline Chromium `show-browser-13..14` checked
  the interactions and 41 excerpts at seven
  widths. The 34 distinct Python files were
  unchanged between those attempts. Export
  check `show-export-07` stopped before replay
  on a count of six new files. The extra one
  was the two-word vote on returning to the
  other editor. `08` ran all six and matched
  the five relay digests and the corresponding
  vote in `show-quiet-01`.
* [The browser test](../../scripts/test-programs.cjs)
  in attempt 14 also runs the two votes for
  every layout. 747 show a split. 1,396 agree
  but show identical second pairs for opposite
  decisions. 44 preserve the decision. In every
  case the suggested change uses the fewest
  role edits to reach an 18-word solution.
  This finite check concerns the model on the
  page. The arbitrary-waveform proof and the
  selected RTL and gate replays above give
  different kinds of evidence.

* After [the restart proof](collective-aperture.md#two-votes-on-one-installation),
  `show-relay-08..12` reproduced all five earlier
  RTL results exactly. `show-check-relay-08` and
  `handoff-edit-02` checked the quoted hexadecimal
  words, counts and both votes **together** in
  Lean. `handoff-negative-02` changed the first
  pair, a retention time, the second pair and a
  voter decision separately. All four altered
  claims failed as false.

## A route from a fresh checkout

Reduce unnecessary dependencies in the local
replay. Keep the existing host, assemblers,
peer models and provenance checks. A reader
should be able to run the three acts with
Python and Icarus and opt in to a small Lean
check without running the foundation gate.
Try the one-wire [swap](collective-aperture.md#one-loop-of-wire)
as a bridge from programming one device to
connecting devices. Compare real edited exports,
including the timing failure. Keep checked
mathematics and observed behavior separate in
the output. The offline desk must work without
installing anything.

Use fresh `show-*` attempts and the same short
comparison limits. Keep the largest sweep under
a million public chip edges per run. Use one
Lean thread for targeted checks and the pinned
local toolchain. Before closeout test on tracked
source files only with no repository-specific
build cache, in an isolated fresh comparison
directory. Keep receipts and failures.

`show-deps-01..03` traced the modules loaded by
`runpy.run_path("scripts/demo-programs.py")` on
Python 3.12 with `scripts` on the path. Count
the actual source files under this checkout
in `sys.modules`, before invoking main.
Moving [summary](../../scripts/collective/bank.py)
out of the suite catalog reduced 274 files
(197 collective) to 152 (75 collective) at
this step. The host and competition runners
retain their original dependencies. The
catalog still exposes the same function.
`show-identify-05..06` reproduced the full
three-probe and autonomous suites, including
both digests and every result row.

### Can a clock carry a result?

Test the unmodified A128 sensor image on
readings differing in their last bit. The
final wait starts immediately after the
24th data cell. Its first poll may see the
old bit. If pulse 25 changes width, try
connecting **only PD_SCK** to a second chip
with a fixed installed program. Can the chip
detect whether the reading was even or odd,
without a host reading the sensor or a second
data connection? Check both other suffixes.
Keep the ready delay and digital return model
explicit. Account for a receiver, fanout,
service and synchrony. Include a mistimed
observation. Use the same small local limits
as above, and make any counterexample part
of the demonstration. Verify the timing in
Ready before inferring a general rule.

The [clock by itself](collective-clock.md)
distinguished four situations on RTL. Pursue
this as a short programming example. The
listener must learn the result using only
one input and the original chip.

[Clock programs](collective-clock.md#check-your-edit)
now have a joint proof and an editable replay.
Make the optional check just as easy to run
on the vote editor, even when a visitor asks
for a broken ballot. Keep the on-ramp small.
Try one local calculation per participant from
a nominated input trace, then a separate
check of the feedback connections. Require
that no other closed execution is possible
from the indicated installed state through
the check horizon. A delayed faulty path to
one receiver may give it different observations.
Keep these checks distinct from theorems
for arbitrary fault histories. Decide whether
the gain in coverage and explanation warrants
the cost after measuring it on actual edits.
Use the same short simulation and proof limits,
new `show-*` directories, one proof thread,
up to a million public edges per comparison
and no new runtime dependency for normal RTL
use. For a local proof of one edit try to
stay within a few seconds once built. Test
mutations in claims as well as programs.

## Why trust a broken run?

The ballot editor can demonstrate a *failure*
of agreement. A theorem assuming the timing
bounds would say nothing about this edit.
Run from the repository root, with Icarus
available.

```sh
python3.12 -B scripts/demo-programs.py --vote 0000111 --fault 4 --wave 0011 --low 1 --listen
```

The emitted `Check.lean` contains one row per
chip. Here is the check in three parts.

1. [Summary](../../Pinwheel/Collective/ReplayVote.lean)
   matches each idle setting, START count and
   instruction word to the source. It binds
   the printed contact values to the recorded
   inputs and bounds each decision time.
2. **Isolated** runs Ready on those inputs. At
   *every* tick check all drive pins and check
   that each honest chip goes from FREE through
   BUSY into the claimed local state exactly
   when advertised. The extra listener has no
   outgoing connections. A reference chip runs
   at the fault site, but its output is entirely
   replaced and its vote is never used.
3. **Wired** computes every input again from
   these outputs, connections, delays and the
   faulty sink script. In particular a perfect
   calculation on impossible inputs cannot pass.
   [Board.certify](../../Pinwheel/Collective/ReplayCircuit.lean)
   proves these local checks compose into an
   existing, unique run up to the chosen horizon.
   Any first disagreement would require earlier
   different states. Even a zero-delay loop
   reads the registered outputs *before* the edge.

The installed state in the proof is free with
generation one, released pins and the two
pre-launch bus samples. Tick zero accepts
START. All subsequent commands through tick
`L+6` (simple) or `3L+12` (others) are idle.
This covers the first retained state on every
chip. The proof is for that edit. The
[universal arguments](collective-echo.md)
also quantify over unobserved fault actions.
RTL independently exercises loading, host
transport, repeated readout and RELEASE.
The proof does not establish physical delays
or that a Verilog simulator produced the
numbers quoted to Lean.

With just one LOW tick the two contacts
are at 2 and 6. The buses go from both low
to B released. Devices 1–3 retain yes at
11. Devices 5–7 and the listener retain
no at 9. Set `--low 2` and repeat with
the same fault. The ballots now agree.
Both are checked predictions of Ready.

Local `show-replay-proof-01..02` built the
two modules. `show-judge-vote-01` exposed
a dependent index mismatch in the generated
check (`show-check-judge-vote-01`). Binding
each index to its election fixed elaboration.
`show-judge-vote-02` checked a 48-tick case
(`show-check-judge-vote-02a`, 0.67 s warm
including Lake). `show-judge-vote-03` covered
12 elections on 166,243 digital chip edges,
including delayed taps, all three programs,
no fault, a stuck fault, pulses and splits.
`show-check-judge-vote-03` checked all 12.
`show-vote-negative-01` changed one item
at a time in the example above. Lean rejected
the word, count, contact and fault label at
Summary, the script, off-contact input, lag
and late receiver at Wired, and the output,
phase, deadline and listener decision at
Isolated. The off-contact change leaves the
answer alone. A final-answer test would miss it.

## One optional proof command

Make every short replay emit a local
`Check.lean`. Add an option to build the
relevant modules and run it. The judge
should know what each proof checked and
which facts come from pin replay. Start
with source word equality for the four
personalities and the editable sensor.
Use the existing closed results where
available. Fail visibly on missing tools,
version mismatch or rejected claims.
Permit up to ten minutes for each local
proof build, one thread, no downloaded
packages, separate digital observations.
Keep the short replay budgets above and
use fresh `show-*` attempts. Test both
cold and warm before recommending a path.

[Checks](../../scripts/collective/demo_checks.py)
runs Lean 4.33.1 with the inserted imports,
local build, rehash and warnings as errors.
It checks that the generated file and the
local Lean inputs on those import paths stay
unchanged. `passed.json` distinguishes
generation from checking with `lean.checked`.
It lists scopes. On a proof failure look at
`rtl.json` and the logs. The Lean statements
do not attest the simulator, the local tools
or the provenance of quoted numbers.

* `show-check-images-01` lacked the local UART
  object. `show-check-images-02` built the
  required modules first and checked the
  earlier four uploads and sensor edits.
* `show-judge-all-01` took 12.2 s for RTL
  and 15.6 s including the proof option with
  dependencies built. `show-judge-opts-01`
  records nine additional commands, including
  gaps 1 and 256, a lost handoff, an erased
  rule, both scheduled layouts, a fault-free
  vote, ordinary use without Lean and the
  12-case timing grid. For the scheduled
  layouts Lean checks the specification.
  For the grid the delayed B1 → B2 path has
  a proof. Other out-of-range paths keep
  just the source and specification checks.
* `show-judge-reject-01` changed the quoted
  first UART word from ending in 4 to 5.
  `show-judge-rejected-01` kept the RTL result
  and Lean's error, no success receipt.
  `show-judge-unit-01..02` passed 19 tests
  including missing tools, mismatched version
  and a changed file.

## Pay only for the argument you use

The warm run hides a large dependency. Its
five targets bring in 663 local Lean modules.
Of those, 627 lie under `FlowQuietSlip`.
Earlier experiments are valuable in their
own right but few of them should be needed
to check a job assignment. Separate the
shared mathematical problem from the
particular timing solution. Preserve existing
names and statements. Check affected users,
including the earlier scheduled example.
Change imports and factor material only in
the research branch's collective modules.
Inspect the closure locally with Lean and the
foundation import convention. Aim for well
under 200 modules and measure a fresh build.
Allow up to three Lean build threads for
library checks as before. Use one for the
judge path. Keep fresh `show-*` logs.

Compare the default `--prove` from two
empty build trees, before (`ab8beca4`) and
after factoring. Same pinned tools, one
Lean thread, one run per version. Stage
read-only inputs from local Git blobs in a
fresh test directory, excluding history,
other worktrees, databases and build
outputs. Copy ordinary tracked script and
proof sources and the four RTL files.
Compare the generated Lean checks and the
RTL result rows, allowing for output paths.
Record dependency counts and wall times
as local observations. No timing claim
about other machines. Allow another
attempt after setup trouble. Keep each
source fixture and log in a separate
`show-portable-*` until review. Budget
up to 2 GiB for these two fixtures.

The new boundary is the
[problem](../../Pinwheel/Collective/FlowReturnProblem.lean)
on the mathematical side and
[transfer endpoints](../../Pinwheel/Collective/FlowTransfer.lean)
on the machine side. The original appointment
and directory proofs use exactly the same
definitions as the simultaneous layout. Read
[the two paths](collective-return.md#editing-a-program-without-losing-the-theorem)
from there. The scheduled demo only requests
the problem theorem for an edit. Building
`Pinwheel.Collective.FlowReturnSpecialize`
still checks the earlier conditional timing
and wiring theorems.

Import study under `build/collective/show-import-*`.

* 01 and 02 found that Lake's import
  minimizer requires the new module system.
  04 tried an unavailable method on a
  constant. 05 inspected the constants in
  the types and bodies of the compiled
  `Flow.Quiet` declarations directly.
  For instance the 554-file dependency
  from `FlowQuietCell` supplied just
  `Signal.Accepted` and `Signal.silent`
  beyond the local detector rules.
* 06–10 rebuilt both users. 03, 11 and
  12 compared visible names and expression
  hashes under `Flow` and `Admit` reachable
  from both targets together. Restored
  the old order of two implicit Nat
  arguments of `Signal.silent`. 13
  rebuilt the targets with two further
  clients. 14–15 found the same 5,294
  names with matching type hashes for the
  authored declarations. Four generated
  types varied, two match auxiliaries in
  `Machine.blockA/B` and two equations
  of the proof-bearing `Route.left/right`
  definitions. Body hashes varied for
  those two definitions and the match
  auxiliaries. The comparison omits
  internal names and theorem bodies.
  It is a regression diagnostic. Lean
  independently checked the declarations.

The [default tour](../../scripts/demo-programs.py)
with `--prove` in two fresh local fixtures
gave these times in seconds. Both used
the same external tools already installed
here. One sample each, including file
system effects. The total includes overhead.

| Local fixture | Git input | Local Lean modules | RTL | Library build | Check.lean | Total |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| show-portable-01 | ab8beca4 | 663 | 11.432 | 273.803 | 2.106 | 287.532 |
| show-portable-02 | 4830ba80 | 118 | 11.007 | 66.070 | 2.327 | 79.492 |

`show-portable-03/run.log` records the comparison.
All five sets of result rows, RTL inputs
and tools agreed. The generated Lean inputs
are byte identical with SHA-256
`d9ced8bce347e192a7b73b375063767913254aeaab5187651367ec4ccb563bb4`.
The fixtures start with no Lake output or
Git directory. Their `input.json` manifests
name the source blobs.

## From one device to two

Give the [clock reader](collective-clock.md) a
short path in Act I. A reader should be able to
change just the low data bit, see the different
response of pulse 25, and then break and repair
the listener's predictions. Distinguish the peer
signal, sender output and delayed observation in
the trace. Show the actual Python and the cost
of an extra sample or wait. Preserve the four
installed personalities and two-read test.
Offer the proof option from every act with a
claim specific to each edit. Use the existing
offline controls, export checks and width sweep.
Compare predicted timing against the stored
public pins. Add fresh runs where necessary,
at most 1,000,000 RTL chip edges per comparison
and ten minutes apiece. Reuse existing local
tools under the previous no-network policy.

[Tap the clock](../programmability/index.html#clock)
now jumps to the first sample differing
from the true label's nominal code. Change
only the final data bit, try a late A64,
take a fourth sample, slip a second tick
and finally wait for the new rising edge.
The queued bits are the listener's result.
Naming them takes a later host lookup.

* `show-browser-15..16` exercised the
  offline page under Chromium. The latter
  checked 51 command/excerpt pairs, 42
  distinct Python files and seven viewport
  widths. On A64 the two divergences appear
  at script ticks 868 and 853 respectively.
* `show-judge-clock-01` records four further
  cold RTL and Lean edits with the library
  built. `show-export-09` ran the eight
  distinct listener exports from 16 under
  Python, reproducing the two pin digests,
  bits and label for each of these rows and
  four from `show-judge-all-01`.
* `show-display-clock-01..04` developed the
  page checks. 04 compared those CLI receipts
  and the saved 32 + 16 pairs from
  `show-clock-05` and `show-clock-07`, including
  functional gates. It checks instruction
  images, timing, costs and pre-edge public
  levels in the displayed intervals. This
  is separate from executing Lean and RTL.

## Share just the input rule

The cold log still charges the job proof
for serial loader lemmas. Check whether
`Bank.sample` can be shared on its own.
Keep the original session theorem using
that definition. Require both builds, the
public replay client and a fresh fixture
compared to 01 by the same criteria and
limits as above. Allow another 512 MiB
for the fixture. Leave the existing loader
imports available to replay clients.

[BankPins](../../Pinwheel/Collective/BankPins.lean)
now needs only the types for sampled-ready
execution. The sampler is unchanged. Its
low-drive condition is proved at the
[application](../../Pinwheel/Collective/FlowQuietSample.lean).
`show-import-16` rebuilt both
`Bank` and `FlowQuietSlip`. 17 checked
`scripts/CollectiveBank.lean` with warnings
as errors.

`show-portable-04` at `9d2c7f06` loaded
114 local Lean files, with 11.412 s for RTL,
50.646 s for dependencies, 2.214 s for
the generated check and 64.362 s overall.
05 found the same result rows, RTL inputs,
tools and exact `Check.lean` bytes as 01.
This replaces no earlier receipt.

## Edit or synthesize the reader

Extend the existing clock editor. Make
the sample phase, period and count
individually editable. Offer the
[optimal listener](collective-clock.md#compile-from-a-timing-budget)
from a delay allowance. Keep it possible
to change only the actual slip. Give one
click from a good design to a first
indistinguishable pair, then back to a
working alternative. Show that two
decoders with exactly the same RX can
disagree. Charge the host for decoding.
Test the saved ledgers, the emitted
programs, timing claims and the boundary
on a narrow screen too. Use the earlier
local comparison limits and retain
screenshots and scripts in fresh
`show-*` attempts. For UI model comparisons
allow 100,000 parameter tuples in ten
minutes per local run, with one additional
Node process and no browser network.

[Design a reader](../programmability/index.html#design)
starts at +1. The nominal table has no
entry for `1101`. The three-bit code
correctly says A64. At +2, B32 can
also give `1101` at that very delay.
Click through the rows to see both
inputs, or use the two buttons for the
first ambiguity over **all** allowed
delays, even +0 and odd +2. Fitting
again buys another WAIT. The one-tick
case is a useful surprise. The RX word
is complete at 865, four clocks before
rise 27 reaches the tap. The host knows
the result only when it reads that word.

* `show-browser-17..19` include the
  editor. 19 checked 62 excerpts across
  all acts, seven widths and the live
  four-input comparison. `show-export-11`
  checked that all 62 Python files (53
  distinct) were unchanged since 18.
* `show-design-01-1..11` replayed the
  edits with `--prove`. `show-export-10`
  checked the exported programs against
  those receipts. The +1 compiler output
  and the hand edit `Reader(4, 4, 4)`
  give byte-identical histories on both
  devices. Testing the rating uses the
  experimental delay. Decoding uses
  only the bits and reader parameters.
* `show-display-fast-01..02` compare
  the stored clocks, images, deadlines,
  words and labels. 02 includes those
  eleven edits, the earlier thirteen
  hand edits and the 80 paired examples
  with both digital backends. Run
  `python3.12 -B scripts/check-program-display.py --clock-grid`
  with Node on PATH for the additional
  1,322 programs × nine delays × four
  classes. This last check compares two
  executable models. It costs no RTL runs.

## Retain the sampler identity

The split makes the pre-existing check of
`Bank.lean` alone incomplete. Record both
source digests on new `CollectiveBank`
runs. Check them on either side of build
and execution, including cached builds.
Test source changes with mocks, then use
`--source-only --suite timing_cells` and
compare trace identity with the earlier
five sessions. Keep script and library
digests separate. The old receipts still
refer to their own source revisions.

`show-import-18..19` passed eight tests
and five source sessions, 308,503 chip
edges. 20 also required the same driver
hash as `language-scenes-source-01`. It
failed. `57dedb85` added bounded guards
in the meantime. 21 verified driver and
library hashes against each run's own
commit, then compared every field except
those hashes, partition metadata and
the source-only flag. Same programs,
stimuli, replies, budgets and trace
digest `35ac4cad04999ab043fad311ca024fef27b0a91045f6a0debd41bd1b96ae929b`
as those earlier source sessions and
the corresponding RTL and gates from
`language-scenes-01`. New runs have
`sampler_sha256` in addition. From `88f00fe3`
the [word decoder](../../Pinwheel/Collective/BankUnpack.lean)
is shared with connected date proofs.
`decoder_sha256` identifies that third
library input. Compare full receipts only
within the same schema and with the same
replay sources.

## A smaller example of a reply as an address

Try giving a programmer an entire yes/no
table and no job-specific vocabulary.
The [fold experiment](collective-fold.md)
asks what a single scheduled contact can
carry, and what it can control without
an intervening host read. The larger
repair and all failure controls stay.

## From the same lookup to the vote

[Seven chips, two wires](collective-two-wires.md)
asks if we can move from one act to the next
by reprogramming a powered network. Compare
the general-purpose table and the two-bank
predicate on the same inputs and the same
connections. Look for a compiler rule in the
difference between the signals at a pin and
the ones an instruction actually consumes.

## Where the laboratory belongs

Keep [the editable laboratory](../programmability/README.md) available
as an offline experiment. A reader can run the same Python command
without using a browser. The new `--board` and
[second spare](../../examples/second_spare.py) examples are available
at the command line. Keep [the existing website](../explorer/README.md)
and its seven pages independently reproducible. Neither the site
generator nor the deployment workflow needs to change for this review.

For a later presentation pass, lead from the **Composition** experiment
to a new **Programmability** experiment. The question changes from
“can I replace this implementation?” to “what else can I program on
the same implementation?” Preserve every existing URL and anchor.

1. Add an entry to `EXPERIMENTS` in [the renderer](../../scripts/explorer_site.py)
   and a link in the experiments directory. Render the lab in the
   existing page shell with a short script-free example and its
   assumptions. Inline the same local sources in the generated page.
   Keep relative navigation usable from `file://`.
2. Give each editable claim a route back to a source file, a local
   command and its evidence level. Label the browser's calculation as
   a prediction. The repository checks run the actual assembler, proof
   checker and simulators. Never embed the local gate inputs, device
   logs or machine-specific receipts in the page.
3. Exercise the current [site](../../scripts/test-explorer-pages.cjs) and
   [lab](../../scripts/test-programs.cjs) separately first. Then run
   the **same edits and exports** against both renderings, including a
   split vote, an unsafe delay and a changed repair. Require identical
   exported programs and compare their answers to local replays. Keep
   recording validation, offline navigation, narrow-screen and
   script-free checks. Review publication separately.
