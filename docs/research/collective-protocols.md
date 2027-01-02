# Computing together on the Pinwheel pins

Investigation opened 2026-12-29 on `codex/collective-protocols` from
`37b4ef8f`. The [competition candidate](status.md#jane-street-entry)
stays fixed. These experiments use the
[public interface](../jane-street-8x4-entry.md#the-architecture) and
[sampled-ready instruction set](../protocols/streaming-ready.md#mechanism).

**Start here today.** [Program the pins](../programmability/README.md)
through three demonstrations and a fourth program you can change.
[Review the investigation](collective-review.md) from the algebra
of dates to a [single board with two programs](collective-two-wires.md).
The sections below preserve the original question, choices and
comparisons in the order in which they arose.

## Question

Can several chips learn something about their *joint* inputs just by
driving, waiting and sampling? A good first test is to change both inputs
without reloading the programs and get a single answer back from a chip.
Count the cost of choosing the code, pin connections, time reference, host
commands and decoding. A short time on the bus might hide a long upload.
One extra tick can change a decision even when both parties report success.

## Initial allocation

1. Recover the earlier in-memory trials as replayable public-pin tests.
   Keep the incorrect results too. Require independent expectations and
   compare RTL with selected zero-delay guard-03 gate cases.
2. Derive a prediction for synchronized delays. Test equality, disagreement
   and arbitrary finite relations. Look for an optimality theorem with
   explicit hypotheses and a counterexample outside them.
3. Try to displace the best design with a resident program. Compare with
   exchanging the data and with computing on the host. Count the inputs
   to every participant, including helpers.
4. Challenge successes with skew, stalled inputs, unequal clocks, and
   missing or late replies. Separate digital timing from electrical claims.
5. Explore composition and synthesize programs. Prioritize an unexpected
   result or a sharp limitation over adding another protocol name.
   Check useful invariants in Lean and test the emitted words separately.

The approved first investigation is local, with incremental commits. Budget
the initial decision at 12 hours (2026-12-30 07:11 UTC). Prefer one experiment
at a time, up to four simultaneous simulator processes on this 24 GiB host,
and bounded proof builds. Keep new generated results in fresh directories
under `build/collective/` and routine Lean objects under `.lake/`. Stop a
run on invalid comparisons or resource pressure, retain the failure, then
revise the test. No new layout runs, publication or changes to the entry.
Source, evidence and remaining questions belong here under the
[project workflow](README.md#artifacts-and-closeout).

## Choosing the demonstration

Our first choice at scale was to **change one data bit and watch 255 decisions reverse**.
In the [admission experiment](collective-admissions.md#both-replays-reproduce-the-full-cascade)
a wire says yes to a job. That pulse prevents
future conflicting jobs from saying yes in turn.
Each job has its own list of earlier conflicts.
The host sends the whole schedule without knowing
any intermediate answers. One receiver gets the
parity. Each participant can also tell which
earlier job blocked it, by timing its own finish.
Count the 774 devices, their uploads and all
the concurrent host ports when showing this.

What to look at next depends on the question.

* Start with a [common calendar](#first-decision-december-30).
  One device per participant. Show time accumulating a count.
* Let the next sample depend on the previous result.
  [Repeated arbitration](collective-arbitration.md#both-digital-replays-agree)
  gives a **measured communication comparison** with
  [a proved lower bound](collective-rounds.md#4592-is-certified).
  Use it to explain why feedback can save public bits.
* For the mathematical limit, [let a guard hear itself](collective-self.md).
  Now a single stored instruction plus HALT can interpret
  timed inputs as [any forward periodic function](collective-switches.md#exact-action-on-a-periodic-timeline)
  on positive phases with a spare zero. It can even
  [undo a permutation](collective-switches.md#which-programs-can-undo-themselves)
  while equalizing elapsed time. Show all the TX streams
  that provide this control.
* For a computation involving private inputs at every
  step, [admit conflicting jobs](collective-admissions.md)
  or [look up the next address](collective-handoff.md).
  Another [one-bank encoding](collective-revival.md)
  uses the complete absence of a live speaker as an
  instruction. It gives an exact slot cost for every
  finite table.
* For a schedule without that feedback, let a bank
  of counters race to [resolve a shortage](collective-deadlines.md).
  The first marker addresses a policy, so even its
  timing uncertainty has a communication cost.
* To follow **different answers from the same
  transfer**, let each supplier ask for a
  [rank](collective-standings.md) and each buyer
  for a [minimum matching cost](collective-assignment.md).
  There is an [exact limit](collective-listeners.md)
  on what can be added directly to one clock.
* To program with the replies, let a
  [listener](collective-checkpoints.md) drop out
  permanently at a failed test. [A group](collective-rectangles.md)
  of survivors can now answer a question about
  two prior winners. [Two groups at once](collective-coincidence.md)
  change the exponent in the price of parity.
  [Pooling two zero cases](collective-axes.md)
  attains the minimum width for one fixed vote.
  Try letting a listener [become a supplier](collective-opportunities.md)
  inside the same transfer.

The cheapest and most expressive choices need not
coincide. Distinguish the number of bits **edited**,
the number **transmitted**, and the number that can
be **observed publicly**. Every claim about an
alternative method uses a specified comparison model.
A programmable CPU or a different feedback network
can lie outside it.

Local research commits are preserved. The
[publication audit](collective-review.md) identifies
the full-range overage and the measured review
milestones. No publication or submission is part
of this study.

## First decision, December 30

**Build the demonstration around finding a common time.** The
participants know only their own calendars. They can learn how
many slots they share, whether those form long stretches, who can
offer the best alternative, and whether anyone still has an unmet
need. Each question has a different use for time. These are separate
runnable programs. Switching networks costs wiring and startup.

1. Start with [counting](collective-intersection.md). Every person
   runs the same two words. A common slot acknowledges itself one
   clock later. For 128 calendars of 2,048 bits this gives **731**
   from each local BUSY fall. No collecting processor receives
   calendars. Timing the fall and following rises to service the
   stream are real host obligations.
2. Move one bit so a run of 16 splits into two of eight. Keep the
   count unchanged. The [window chain](collective-runs.md) detects
   the loss with the same pass over the calendars. A different
   arrangement tolerates changing path delays by subtracting
   neighboring completion times.
3. [Rank](collective-ranking.md) by overlap, using the *first*
   reply to suspend later replies. Equal scores answer together.
   Changing the query can turn the union of tied payloads into a
   single winner's payload. No host sorts the scores.
4. [Vote](collective-vote.md) on whether any private need lacks
   support anywhere. Everyone gets the Boolean result through RX.
   In the 31-party example one changed private bit flips all 31
   replies and leaves the other 4,216 runtime replies unchanged.
   Allow each remote observation a tick of error.

The fourth makes the cleanest communication comparison. With fixed
parallel service, 4,096 items take 18,484 clocks from reset through
release including one tick of launch spread. Any correct deterministic
**serial** binary broadcast protocol needs at least 20,481 bits in
the worst case, including interactive protocols with free local
computation. A [prefix code](collective-compatibility.md#a-serial-construction-within-56-bits)
comes within 56. No side channel is allowed for silence, speaker
identity or elapsed time in that serial model. Our result trades
93 independent host ports, clock alignment, devices, local links and
simultaneous resolution on a shared wire for elapsed time. It gives
no such lower bound against another parallel network.

### What to program

The electrical operation remains a meet at every instant. The
mathematics changes with what one **does with its history**.

| Operation | Information in time | Limit or construction |
| --- | --- | --- |
| Wait for the last release | Maximum | [Equality in five rounds](#how-long-must-equality-take) |
| Look back at an earlier slot | One tick of accumulated lateness | [Rules on a single wire](collective-rules.md) compose by causal order |
| Let an acknowledgment take an extra tick | Sum of local products | [Triangles](collective-triangles.md) use seven positions for parity and eight for exact counts |
| Change who owns a test | Which products can share a position | [An independent edge veto](collective-ownership.md) can undo the entire saving |
| Keep the next eligible sample time | A phase | [One guard](collective-cycle.md) preserves cyclic order, even with spare states |
| Cross two outputs back into tests | A programmable state | [Every map on five states](collective-feedback.md) in 24 symbols, [larger compilers](collective-scale.md) with explicit budgets |
| Count matches along each path | Two additional integers | [The cost of preserving alternatives](collective-weights.md#a-price-for-keeping-four-alternatives) changes at four states |
| Select an entire update by unanimous consent | A state transition and two signed contributions | [One inequality survives](collective-choice.md) when both choices preserve five states |
| Finish with a low wire | Two stopping times | [Recover the final state and both totals](collective-readout.md), up to twelve phases with unrestricted positive balances |

The fastest protocols found exploit a simple operation directly.
For example, sum of products costs one raw TX bit per operand per
position. Universality by feedback spends 24 symbols for one of the
five-state library's transformations before state readout.
[The calendar program](collective-readout.md#an-example-to-run)
counts both slots and runs. Even the interval between its two
stops answers a useful query. Next, seek a lower cost of programming
and a small change to the single-guard rule sufficient to lift its
order restriction. Keep this as a mathematical comparison with
the unchanged chip.

The [journal](journal.md#2026-12-30--simultaneous-interactions)
records proof builds, source replays and controls separately.
The large panel numbers above refer to digital source replays.
These do not qualify a shared electrical bus or a board.
The [entry](status.md#jane-street-entry) is unchanged.

### What distinguishes the programming models?

[RP2040 PIO, chapter 3](https://datasheets.raspberrypi.com/rp2040/rp2040-datasheet.pdf#page=313)
offers small instruction streams with waits, jumps, shift registers
and simultaneous side-set. [TI's PRU](https://www.ti.com/lit/an/sprace9a/sprace9a.pdf#page=4)
is a processor with directly accessible pins and, for example, 5 ns
pin granularity at 200 MHz. Both can reason about time.
[Sandeep Mistry's Pico example](https://github.com/sandeepmistry/pico-rmii-ethernet)
already uses a 50 MHz RP2040, PIO, DMA and both cores for 10 Mbit/s
RMII. Our [50 MHz example](ethernet-five.md) checks the 10 Mbit/s
**serial transmit** cadence to an external PHY. The two interfaces,
resource budgets and evidence are different.

The interesting Pinwheel question is which computation follows
from repeating a sampled wait, updating drives, reserving bits
and choosing the idle levels. No local branch on the answer or
network-aware instruction was added. For these particular programs
we can trace a short list of words to a timing invariant, a collective
answer and cases where it fails. This is a method of programming
existing devices. No exclusion of equivalent PIO or PRU programs,
competitive speed record or historical priority follows.

## How long must equality take?

In the [elapsed-time model](../../Pinwheel/Collective/Coding.lean), a
participant represents its value by a list of nonnegative integers. Use the
same codebook for everyone. Each round begins in synchrony and costs 14
clocks plus eight times the largest digit in that round. Only the time of
the final rising edge is available to the decoder. This excludes watching
intermediate edges, looking at one's own input while decoding, varying the
number of rounds between values, or using different roles.

**At least one byte must take 126 clocks to compare with itself.** Here is
the argument behind `byte_lower_bound`. Delete the first digit of each
codeword. If two tails now coincide, the mixed run takes exactly the same
time as the self-comparison of the larger head. No decoder can make both
decisions correctly. Thus the tails must all be distinct.

If every agreement finished by tick 125, a word of length r could have
total weight at most floor((125 − 14r) / 8). Count the tails with at most
that weight. For nine or more rounds even the base cost exceeds 125. For
zero through eight rounds Lean enumerates the possible tails and checks
that there are fewer than 256 in every case. This argument allows unequal
weights and arbitrary digit sizes.

**Five rounds attain the bound.** Choose the first 256 of the 330 ordered
five-tuples of weight seven. For two such words the final rise is at

\[
  126 + 4\sum_i |x_i-y_i|.
\]

This follows by doubling the sum of coordinatewise maxima. The smallest
nonzero distance is two. A reference rising at tick 136 distinguishes the
two cases if the raw input used for the final decision comes from six
clocks after the last rise. With equal inputs this is tick 132. With
unequal inputs the earliest is 140. The `byte_book`, `byte_time` and
`byte_decision` theorems check the codebook, identity and decision rule.
The 126-clock optimum concerns **agreement** in this model. Neither the
upload time nor worst-case disagreement time is optimized by that theorem.

```sh
lake --no-cache build Pinwheel.Collective.Coding
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag byte-example --suite byte_cases
```

The Python arithmetic test covers all 65,536 ordered byte pairs. The last
command checks six public-pin examples with Icarus (`iverilog`, `vvp` on
PATH). Use a fresh tag on each run. It makes a separate measurement of the
engine assumptions above. The ideal time formula by itself says nothing
about clocks drifting apart, output loads, the board or fabrication.

## Two instructions per chip

Two senders each have a bit for every slot. They want one answer. Is
*any* slot acceptable to both? Each loads the same two words, then sends
its own bits through normal TX exchanges. A third chip loads a different
two words and returns a single bit in its normal RX stream. No chip
depends on the value of another host's operand at load time.

Wire two pulled-up lines. Every output either sinks its line or releases
it. Connect output 0 of each sender to **ready** (input 0), and *both*
outputs 1 and 2 to **event** (input 1). The observer listens to both.

| Sender state | Output 0 | Output 1 | Output 2 |
| --- | --- | --- | --- |
| Idle | low | release | release |
| Waiting for data | low | low | low |
| Low phase | low | TX | low |
| Guarded high phase | release | TX | release |

Here TX sinks for zero and releases for one. Each sender waits for
ready at high. Output 2 repeats the ready drive during a cell. This
prevents an event from straddling two data slots. When ready is high,
event is the intersection bit. When everyone returns to idle, event
rises with ready low. That last event provides the negative answer,
even if the input sets never overlap.

Start all senders with equal, positive lengths and empty TX queues.
Arm the observer **after** idle has been suppressed, then feed the
senders in any order satisfying the slot timing requirements. The
observer waits for event and records ready from the very same sampled
input pair. In particular it does not read ready two clocks later.
Keep everyone in the same transaction until all results have been
drained and released. A missing sender can block progress indefinitely.

The [programs](../../scripts/collective/programs.py) and
[connected trials](../../scripts/collective/resident.py) use the same
host path as the other experiments. On startup the wire can be high
even before the first START. The first attempt `event-01` counted
that as a slot and failed the trace assertion. `event-02` retains the
startup transitions and checks the slot sequence from the last offer.

```sh
python3.12 -B scripts/check-collective.py --tag resident-example --suite resident
```

This two-word program uses every output of each sender. In the ideal
model the tied low drivers do not fight each other. Real pull-ups,
pad turnarounds, threshold crossings and the fan-out budget need
separate analysis. Both correct framing and sufficient time for the
observer to sample matter.

## Counting without a common clock

Leave the senders unchanged. To decide whether **at least k** slots are
common, prepend the following pair of waits (k-1) times to the observer.

1. Wait for event high.
2. Wait for ready low.

The low phase keeps one long match from being counted several times.
The terminal state is especially useful. Event stays high and ready stays
low, so **both** waits succeed as many times as needed. The final guarded
read gets zero. There is no exceptional timeout path for a negative answer.
This works for k from 1 to 32 in the 64-word memory using `2k` words.
This is a capacity statement about this program, with a timing contract.
Missed highs or missed intervening lows can change the answer.

For byte equality, let each sender independently choose the four positions
of its label among 11. There are 330 such choices. Four positions survive
exactly when every sender chose the same label. Everyone can use the
same encoder irrespective of the number of participants. The transaction
carries 11 bits per sender. There are eight observer words and two words
per sender. The TX queues receive **encoded operands** on every run.
The ordinary host protocol still has to pay for ownership, the frames
around each exchange and draining the receipts.

```sh
python3.12 -B scripts/check-collective.py --tag count-example \
    --suite resident --suite agreement --suite threshold_cases
```

The agreement test has three senders and an observer with clock periods
4, 5, 7, 4 and phases 0, 1, 2, 3. The 32-event cases also exercise a
64-bit transfer. In a positive case the observer can finish well before
the senders. The harness therefore waits for everyone, then samples one
more edge to include the change to idle made by the last completing chip.
The reported `decision` time is the kth matching wire slot or, if absent,
the first idle indication. It excludes the observer's subsequent sampling,
execution and host read.

### Can positive agreement use fewer slots?

Suppose a fixed threshold k on common positions is the **positive**
decision for equality. Give Alice and Bob any encoders, possibly different.
For each value v, choose k positions shared by Alice(v) and Bob(v).
The choices for different labels must be distinct. If u and v used the
same positions, Alice(u) and Bob(v) would pass. In fact we need reject
only the entries strictly above the diagonal for this bound.

Thus the number of labels is at most the number of k-element subsets.
This is sharp. Use each subset as a label for both parties. Intersection
retains k elements precisely for matching labels. The same construction
decides unanimity for any nonzero number of parties. Fixing the parties
into two nonempty groups gives the two-party lower bound as well.

The [Lean model](../../Pinwheel/Collective/Agreement.lean) proves
`capacity`, `byte_lower_bound`, `byte_labels` and `byte_agreement`.
Lean checks the small counts directly. Ten slots allow at most 252
labels. Eleven slots at threshold three allow only 165. Hence for bytes
eleven slots are optimal, and at this width the minimum threshold is
four. The bound assumes a fixed width and a count at least k. Different
decoders, event order, side information and varying lengths deserve
separate analysis. Fewer observer words can also be traded for more TX
bits using the very same construction.

| Threshold k | First width with 256 labels | Available labels | Observer words here |
| ---: | ---: | ---: | ---: |
| 1 | 256 | 256 | 2 |
| 2 | 24 | 276 | 4 |
| 3 | 13 | 286 | 6 |
| 4 | 11 | 330 | 8 |

The experiments above fit in a single TX offer per sender. The 256-slot
option would require refills. All counts exclude host framing. Recheck
with `lake --no-cache build Pinwheel.Collective.Agreement`.

### When the observer is too slow

Successful host status is insufficient. Take two synchronized emitters,
four consecutive hits and the four-event observer. Measure time in sender
clocks starting at the first ready sample. For equal emitter clocks with
no stalls a slot has H = high duration + 3 clocks high, then G = low
duration + 1 clocks low before the next slot. In the table, the observer
period is three sender clocks. Intervals contain both endpoints.

| H | G | Fourth high | First raw sample eligible for the final read | RX | Status of all three |
| ---: | ---: | ---: | ---: | ---: | --- |
| 7 | 5 | 36–42 | 45 | 0 | success |
| 7 | 8 | 45–51 | 51 | 1 | success |

The observer sampled the missed high at 36, 39 and 42. It could use none
of these samples for the final read. A guard that accepts the raw sample
at time t does so at t + 2P, for observer period P. From that raw sample
the next drive-wait can use a sample at t + 2P. The final guarded stream
can first use one at t + 4P because it also reserves a cell and runs its
low phase. In the failing case the last separating low was seen at 33.
At 45 the observer reads idle. The same mistake occurs with equal
four-of-eleven labels for byte zero.

The [timing predictor](../../scripts/collective/timing.py) works from
raw pin histories. The RTL tests check both the returned bit and the
exact public busy-to-idle edge. The `sampling` suite checks all slot
boundaries and preserves the failure. The portable tests sweep every
phase of regular short runs and also vary the data.

```sh
python3.12 -B scripts/check-collective.py --tag samples-example --suite sampling
```

For a single event the condition H ≥ P suffices. For two or more events
on regular slots, the phase-independent bound under test is

\[
  H \ge P,\qquad G \ge P,\qquad
  \max(H, 2P) + 5P \le 2H+G.
\]

The last term accounts for the final transition into the receive stream.
There is also a fast synchronous choice. Low and high durations of one
give H = 4, G = 2. The test observes a new slot every six sender clocks.
These calculations use digital samples and zero delay.

## A variable threshold with two words on every chip

Give a fourth chip one more wire. The two senders still offer raw bit
vectors. A counter waits for event on each of k cells, holding the new
line low until it returns to idle. Its host supplies k as the ordinary
START length. The counter neither sends nor receives any data. A reader
has ready on input 0 and the new line on input 1. It runs the earlier
one-bit observer. The only connection from the counter to the reader
is output 0 of the counter. No access to the internal busy signal is
needed. The [connected experiment](../../scripts/collective/dynamic.py)
also checks busy transitions after the fact.

Each chip has one stream and a halt. This particular implementation
uses synchronized clocks. The [counter program](../../scripts/collective/programs.py)
has low duration five and high duration one. Its next eligible sample
is eight clocks after a hit. Real events last seven clocks with at least
two clocks in between, so exactly one count comes from each. A long
refill pause adds no count. At the end, idle contributes as many extra
events as necessary. If the kth hit is at t, the counter terminates at
t + 4 and the reader sees its release at t + 5. Ready is still high
for a real hit and permanently low in idle. The reader finishes at t + 9.

The controls show why both times matter. Reducing the event width to
five makes the reader too late and loses a real hit. Cutting the
rearm interval to four lets one hit count twice. The read can then
coincide with a different, empty slot and produce a false positive.
In both examples the ordinary host protocol succeeds.

```sh
python3.12 -B scripts/check-collective.py --tag variable-example \
    --suite dynamic --suite dynamic_controls
```

The same six transfers use counts 2, 3, 1, 64, 65 and 33 with zero
rewrites after installation. The last one pauses for 1,024 reader clocks
before refilling a 128-slot test. The additional hardware buys a single
result bit with no unary result to drain. A negative answer can be slow.
With m real hits and k > m, the counter can still need k − m iterations
in idle. The 16-bit START field limits the threshold. The one-bit result
does not hide the input pattern on the wires or in the completion times.

## Order matters

A change in wiring turns the variable threshold into a selector. Let A
mark positions and B provide labels. Move B's output 1 off the event line
and connect it to the reader in place of ready. In its idle configuration
B holds this line low. B's output 2 stays on event to suppress any
premature offer while B has no data. Each sender still waits for the
other through ready. The counter still controls the reader. No instruction
words change.

Ask for the second marked label.

| A | B | A AND B | Marked labels in order | Reader |
| --- | --- | --- | --- | ---: |
| 1010 | 0010 | 0010 | 01 | 1 |
| 0011 | 0010 | 0010 | 10 | 0 |

Both input weights and the entire intersection are the same. The change
in the answer rules out any decoder of just that intersection, including
one using the total number of matches. The extra label line and the
selected observation time carry the missing information. This separation
depends on the observation interface.

Remove A altogether. B's third output marks every slot. A row number
plus one in START selects that position in B's data. For any Boolean
table, the owner of the column can transmit all entries of that column
without knowing which row will be chosen. This is the familiar
[INDEX problem](https://theory.stanford.edu/~tim/w15/l/l2.pdf), with
one party preparing a column rather than a fixed shared table. Three
resident two-word programs suffice under the timing contract. Row count
is limited by START and longer columns require refills. Building and
sending a column costs work proportional to its length in the general
case. There is no claim of sublinear communication.

The [selection proof](../../Pinwheel/Collective/Selection.lean) models
the sampled event and data histories. For every marked slot require that
the read lag fit strictly inside its active interval, and that the next
eligible sample be no earlier than its end and no later than the start
of the following slot. Quiet gaps can contain arbitrary data with event
low. The tail has event high and data low. Then `selection` returns
exactly the kth marked label, defaulting to zero past the end. The
theorems `threshold`, `index` and `table` specialize this result.
The latter uses a representative waveform for an arbitrary Boolean
table and the measured lag and stride of five and eight clocks.

```sh
lake --no-cache build Pinwheel.Collective.Selection
python3.12 -B scripts/check-collective.py --tag labels-example \
    --suite selection --suite lookup
```

The [selector and lookup tests](../../scripts/collective/dynamic.py)
include the two examples, no marked position, a request beyond the end,
a 128-slot refill, and every entry of the earlier three-choice tournament.

### Where five and eight come from

[Pipeline.lean](../../Pinwheel/Collective/Pipeline.lean) checks the
counter and reader instructions against the existing Ready encoder and
reasons directly about Ready `step` histories. Its state at t is the
state before edge t. The input to each predicate comes from two clocks
earlier. Subject to ordinary runtime inputs and a counter already waiting,
a nonfinal match re-enters waiting after eight clocks. The output remains
low throughout. A final match at raw time t releases the counter at the
pre-edge state t + 5. For the armed reader, that raw input leads to an
RX event and a one-bit engine push at t + 7. The reader is completed
before edge t + 10. These are statements about individual transitions
and intervals, conditional on the relevant guard and current state.
They do not assume a hardware delay model outside the digital clock.

### What the connected proof checks

[Linked.lean](../../Pinwheel/Collective/Linked.lean) connects two histories
of actual Ready steps. The `pipeline` theorem delivers the selected label.
The `compares` corollary reads ready instead. In `lookup`, every position
is marked and the input labels are a table column. A zero-based requested
row i corresponds to the counter's remaining count i + 1.

The counter is already waiting and holds output 0 low, including the
two edges in the sampler. The reader is armed for one cell. Every reader
input 1 is the pulled-up value of the counter's output 0. Both machines
get ordinary runtime inputs without reset. The counter sees the events
and the reader sees the labels on a common clock, with valid slots
followed by idle. These are explicit hypotheses. Under them, the theorem
proves a continuous hold up to the selected release, no earlier receive
event in the interval, the exact reader RX event and engine push, and
completion of both machines.

```sh
lake --no-cache build Pinwheel.Collective.Linked
```

The external TX waveforms, initial arming and conditions for host
delivery still need justification when applying the result. In particular,
an engine push does not establish physical delivery or a successful
host transaction. The pin tests check end-to-end transactions on selected
inputs independently.

## Comparing raw operands

[Comparing raw words with feedback](collective-comparison.md) uses
the idle drive of one detector after it halts to influence a second
detector. This gets byte equality down to eight raw TX bits per sender,
with a fourth chip and a third wire. Changing the level between data
bits and the level in the closing sequence also gives unsigned strict
and non-strict order. The two senders run identical programs.

## Replay

Run from the repository root with the [development tools](../development.md).
For a small check use `--suite cold`. Repeat `--suite` to select further
tests or omit it to run the regular and short suites. `--large`
selects the large network tests. The five-state traversal needs
`--suite feedback_full`. The cold cases, some protocol comparisons
and all simultaneous networks need the pinned Lean toolchain.
`--source-only` runs simultaneous networks without a simulator. Its
default is the short group. For RTL and optional functional gates,
put `iverilog` and `vvp` on PATH or set `PINWHEEL_TOOLS` to the root
containing `oss-cad-suite/bin/`. Use a fresh tag each time.

```sh
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag cold-rtl --suite cold
python3.12 -B scripts/check-collective.py --tag cold-gates --suite cold \
    --netlist "$GUARD_NETLIST" --models "$IHP_MODELS"
```

The second pin run needs the unmodified guard-03 release Verilog
`tt_um_pinwheel_streaming_ready_d2.v` and the matching
`sg13cmos5l_stdcell/verilog` directory containing the cell and UDP
models. These inputs are local. The runner checks their hashes before
use. See the [release study](streaming-8x4-guard-release-20261228.md)
for the artifact set. Running with just RTL does not need either file.

The reports under `build/collective/<tag>/` are local. `inputs.json`
records the revision, source files and tool hashes. A successful run
writes `passed.json` only after comparing all requested models. Each
device has one continuous binary trace in its suite directory. Preserve
the first failed attempt and rerun under a new tag.

## Three outcomes from one program

The [three-way comparator](collective-order.md) samples the line twice
and returns the entire order relation. Its two-bit response distinguishes
less, equal and greater in one run with three clocks per bit. Searching
over the pulse and detector timings also identifies two adjacent silent
failures.

## An operation at every position

[All sixteen Boolean functions](collective-logic.md) use the time
difference between a pair of events to address a two-input function.
No extra TX bits are needed for encoding the operands. Every function
uses the same reader, net connections and six-clock period.

[Making the table an ordinary TX operand](collective-table.md) lets a
third owner change the function at every position, even during one
transaction. The two original inputs stay unexpanded. Four bits per
table suffice and are necessary under fixed-length encoding.

## Applying the same timing ideas to a standard interface

The [five-clock Ethernet program](ethernet-five.md) revisits the
50 MHz core question with a single device. It moves the wait to
the start, aligns once to a 10 MHz serial PHY clock and budgets the
quad host refills separately.

## When the host is the bottleneck

[Splitting a stream by time](collective-receive.md) carries the same
576 bits back into two chips through TXD and TX_EN. One listener
cannot sustain the export rate. A difference of five clocks between
the first sampling instants lets two keep up, with separate hosts.

[A single wire and four clocks per bit](collective-line.md) use a
start pulse instead of a second wire. Two different low durations
split the input between otherwise identical receivers.

## State between bits

[Adding over two lines](collective-carry.md) stores the incoming
carry in the time at which a guard can accept its next high.
The reader captures the sum by sampling a second wire once per
position. Neither sender knows the other's digits. Lean follows the
accepted input bits through the four engines to the RX queue. Two
concrete runs start at reset and end at the public quad reply.

## Programs whose state is time

[One guard](collective-cycle.md) admits an exact characterization
by cyclic order. It can compute successive parities and execute all
24 allowable transformations of three states. [Two guards with
feedback](collective-feedback.md) test whether that restriction
survives composition.

## What should the interaction compute?

[Ranked replies](collective-ranking.md) test whether the time
of the first reply can arbitrate later replies on the same wire.
The target is a ranking with ties and no host sorting the scores.

[One data wire](collective-rules.md) asks whether arriving one clock
late can turn a wait into a logic gate and feed another such gate
without exposing a separate control signal.

[Two-sided compatibility](collective-compatibility.md) tests a
stronger conjecture. Can fewer simultaneous wire observations
replace even an interactive binary conversation?

## Simultaneous pin experiments

[Bank](../../Pinwheel/Collective/Bank.lean) uses pre-edge outputs,
possibly delayed, as inputs. Each digital clock advances only its
assigned devices. The [Lean driver](../../scripts/CollectiveBank.lean)
runs the whole network, beginning with reset, uploading each image and
executing every quad command. The programs have no access to the test
oracle. [The checker](../../scripts/collective/bank.py) independently
reconstructs the wire levels, inspects responses and when replaying
RTL or gates uses partitions of at most four chips. It compares the
complete records and checks the connections again after reassembly.
The independent boots in a partition matter. Unless the experiment
uses `joined=True`, the connected part of the test starts after
installation. In the joined version even the cold inputs must resolve
high with all drives off. Neither version models analog edges.

At `47defd93` consolidate the [short and large suites](../../scripts/collective/networks.py)
from the studies below. Recheck short sessions once as a group with
the current Lean driver, including the negative controls. Pause on
unexpected output or resource pressure. Compare overlapping trace
identities with the initial source probes before spending the existing
RTL and functional gate budgets. Allow up to three million chip edges
for this source check, one Lean process at a time. Each trace digest
covers cold uploads in port order followed by the active records in
clock order, with ties in port order. A suite digest hashes
`name`, a space, the lowercase trace SHA-256 and LF, in sorted name
order. Keep receipts under fresh tags. The initial probes have one
JSON per session. The [journal](journal.md) records their identities.

## Verification after the first decision

Starting at `a66479cf`, connect the [network suites](../../scripts/collective/networks.py)
to the [pin checker](../../scripts/check-collective.py). Keep the existing
RTL and frozen functional gate inputs. First compare two controls across
source, RTL and gates. Then repeat the regular and short suites, and
test large suites separately. Compare the digest for the short group
with `networks-pilot-01`. Reconstruct every wire from measured pre-edge
records after partitioning. Keep tested negative results. Any unexpected
result or disagreement stops that run. Do not overwrite its logs.

This uses the same local limits as before and the remaining study
allocations. Plan up to 8.1 million chip edges per model for the
integrated default replay and 18 million for the large RTL tests. The previous regular traces
account for 5,860,896 per model, the short ones for 2,057,683.
Consider large functional gate comparisons only after a successful RTL
result, subject to elapsed time and the budgets in the individual
studies. Keep a single active simulation, up to four simulator
processes and individual proof checks. No additional layout, board
or external work. Track the checked models in the journal.

## Scheduled replay throughput

The [stages](collective-blocks.md#replay-decision)
comparison begins each group of four scripted chips at
once. While replaying the first large gate case, only the
first of the four output files grew. One Icarus process
used about one CPU, the other three waited. The checker
feeds the four **precomputed** pin scripts sequentially.

After this attempt finishes, try driving independent
scripts within one partition concurrently, still at most
four simulator processes with the same individual pipes,
ordered traces, verification, gate inputs and driver.
Keep all genuinely interactive hosts in the original order.
Check a control from the previous run for exact identity of
source, RTL and gate results including the same deliberately
wrong answer. Allow 125,000 chip edges per model for this
comparison. Preserve any discrepancy. Adopt only if the
results match. This change concerns elapsed validation time
on the development machine. It cannot change the hardware
cycle or cost comparisons.

### Decision on replay

`workers-01` at clean `c4fce399` ran all five
`stages_controls` cases (30,076 chip edges per model).
All 20 individual trace files at **each** model
and the corresponding result JSON matched
`stages-01` exactly. The two model reports match
each other. Keep [concurrent feeding](../../scripts/collective/bank.py)
for the independent scripts. This is a correctness
comparison. No throughput ratio is implied by this
single small run.

### Shared-net evaluation

The [large arbitration target](collective-arbitration.md#a-target-with-a-strict-comparison)
pairs one common data line with many different
private lines. The source driver has a shortcut only
when **both** inputs of every device are identical.
The Python pre-edge check also caches pairs.
At 512 voters, resolving the data line separately
at every detector could cost over a billion tap
checks. Try caching **individual** lines. Retain the
original list of taps including every delay and the
sampling period of the receiver. Resolve pre-edge
pins once per distinct line and tick. Continue
checking every observed input independently against
the reconstructed trace in Python, also after RTL
and gate replay. Do not edit an active replay's
sources. No device changes.

First compare the same five `stages_controls`
traces, including delays, and two already measured
multi-guard cadence ballots with private lines.
Use the same source identities and the same
per-clock trace format. Allow 125,000 source edges
for the check. Keep failures. This affects the
cost of simulation only.

### Decision on shared nets

Adopt the change. The seven selected source cases
in `lines-source-01` reproduced every observation,
including the delays and the 56,080 full chip-edge
records as checked by the trace hashes. The first
literal JSON comparison differed at `script_sha256`.
That field identifies the driver being replaced.
Checked that every old value was the digest of
`scripts/CollectiveBank.lean` at `d3f0ab00`
(`fae6f3060339…`), every new value the new driver
(`f640ffbc5f22…`), and there were no further
differences. Repeat this check on the cadence replay.
Keep all other input and result digests in the
comparison. No hardware timing or throughput
conclusion follows from the replay change.

## Joining uneven cold uploads

The [deadline experiment](collective-deadlines.md#pin-selection)
needs a guard followed by a pulse and HALT. Ordinary
senders and the RX have only two words. The current
bank requires equal lengths for connected installation.
Try an optional zero-command prefix on each shorter
upload, in the same initial state **after cold reset**.
Use exactly 245 deselected ticks per missing word
before its first WRITE. Then COMMIT ends together.
The installed images, program counters, source
contracts, host sequence numbers, clock offsets and
all subsequent commands should remain unchanged.
Verify every assumed high, all passive pads and every
boot record. Count the padding in elapsed and device
clocks, with real transactions reported separately.

Defer edits of the runner until the scheduled fixed
driver replays finish. Keep current behavior on equal
uploads and disconnected cold tests. Reuse the
source and pin runners with one problem at a time.
Compare the short admission pilots including listener,
five previous mixed-cadence cases, and the shortest
mixed-width deadline controls. Allow 750,000 source
edges beyond the new deadline study and up to 150,000
edges per digital model to check equal-length replay
if needed. Require exact earlier observations apart
from authenticated driver provenance. Retain any
disagreement, stop and inspect before larger runs.

### Check of the idle prefix

At `5a5cb3c7` the joined boot inserts exactly
the waits proposed above. The [two equalities](../../Pinwheel/Collective/BankIdle.lean)
hold for any number of waits and any remaining
upload. The control check and initialized
loader state are unchanged. The runner checks
the entire padded upload. This also leaves
the split-boot path and its initial low levels
unchanged. Each clock divider still applies
**after** the common install.

`bank-proof-01` built the lemmas and
`mixed-bank-01` passed seven portable tests.
`mixed-baseline-01` compared
`admissions_small`, `admissions_controls` and
`admissions_pilot` with `admissions-source-01`,
and all five `cadence-margin-3-*` traces with
`cadence-source-01`. Every report field agreed
except the source driver hash, independently
checked against `c61a5968`, `2c122095` and
`5a5cb3c7`. All 615,304 chip edges share
trace identity
`0863bbd68c56eec9ea6c4ced4a1856dab465be4fc042e90080fa75332d74c57b`.
Keep the fresh local comparisons with those
pilots. Proceed with [mixed deadlines](collective-deadlines.md#pin-selection).
