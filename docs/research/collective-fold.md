# Can six Pinwheels implement any five-input predicate?

Act II of the [three experiments](collective-showcase.md).
Opened January 2 at `3ebf064a`. The
[repair](collective-quiet.md) uses a result as
an address. Try to make that idea small enough
to draw every wire and program a completely
different task by editing a truth table.

## The target

Five separately held bits, one on each START
as the integer 0 or 1, in a fixed order. The
sixth device should return **one normal RX bit**
with exactly the requested truth value. Any
one of the 2³² tables. No host interpretation of
intermediate results, no TX, no timeout as
data, no new logic. Allow a shared clock and
simultaneous launches. Ask for arbitrary fixed
independent tap delays of 0, 1 or 2 clocks.
Account for instruction memory, wiring, actual
setup, service and readout, including the
common timing signal. Try to break it with
one extra tick. Compare with simply sending
the bits to a processor.

An input bit chooses how long a stream lasts.
An earlier reply chooses when that stream
begins. Then the same instructions produce
a **shifted** table on one output. The next
chip tests for a low on that wire at times
when a second wire is also low. The first
match starts its own stream. Can we keep
the timing error local by having the reader
itself send all the tests?

## What to try

1. Merge two input prefixes when their tables
   of remaining answers coincide. Conversely,
   if a common suffix can separate them, any
   deterministic one-way implementation using
   just a state at this cut must distinguish
   them. Prove this claim with the exact
   observation boundary. A whole waveform
   can contain information absent from the
   state. Keep every layer, including skipped
   variables, to keep ownership fixed.
2. Encode that state by the time of the
   successful test. Alternate closely and
   widely spaced tests so that each difference
   between an incoming and an outgoing time
   addresses a separate cell. Give the two
   counts separate blocks. Find the necessary
   separation under independent delays and
   check the last boundary of each pulse.
   Compare with no retiming and with the
   same spacing at every step. Look for
   smaller schedules for special tables.
3. Lower the construction into the existing
   assembler, checking the 64 words, durations,
   wait budgets and normal completion. Aim
   for proofs both of the construction and
   its compositional use on `Ready.step`.
   Check the generated images independently.
   Require connected, cold RTL replay and
   selected comparisons with the preserved
   functional gate view, with all assumptions
   resolved again on the recorded pins.
4. Make it editable. Let a reader change a
   single answer, compare the sites before
   and after, change an input and break a
   timing bound. Keep the examples small,
   and a path to the larger repair.

The independent reasoning in 1 is the
standard suffix distinction. For context
I checked Randal Bryant's [1986 paper on
ordered binary decision diagrams](https://www.cs.cmu.edu/~bryant/pubdir/ieeetc86.pdf#page=1)
on January 2, 2027 (author's updated copy).
Use a fixed variable order and merge equal
subfunctions. Retain redundant tests here.
The scheduling, costs and the proposed
realization with shifts need their own
arguments. No priority claim.

## Comparisons

Use the [existing language study limits](collective-language.md#comparison-contract)
for finite comparisons and one proof thread.
Use `fold-*` for fresh local evidence under
`build/collective`. A short connected pilot
or set of viewer edits has the [showcase
limits](collective-showcase.md#short-path-to-test)
of one million chip edges and ten minutes per
backend. Firmware words, input truth table,
test contacts, first discrepancies, public
commands and release are relevant evidence.
One execution workload at a time. Decide
any wider pin test here before running it.
Keep Lean, finite model comparisons, RTL,
functional gates and untested electrical
assumptions separate. No changes to the
competition chip or external actions.

## Try adding the addresses first

A simpler control might win. Store the
function at **one** chip. Let each earlier
site add a fixed delay times its bit to the
pulse it hears. Have another site move the
read marker in the opposite direction relative
to the table. This pays for uncompressed
prefixes and accumulated lag. It could also
drop every re-timing strobe and all but
**one** pulled-up wire, and work for **six**
input bits. Test this first.

Use integer script clocks including the
START receipt, as in the repair. Accept at
90. Put four pulses at 256, 280, 336 and 448,
shifted by the low 1, 2, 3 and 4 bits of x
times 14 and the accumulated wire delays.
Put the independent marker at 672 plus 224
if bit 4 is set. Let the table owner wait
for the fourth pulse. Delay a further 448
if bit 5 is set. Begin the 64 cells at 904
plus the low nibble and bit 5 shifts and
incoming lag. Sample 900 clocks after the
marker. The intended physical cell is
`x XOR 47`. Store zero by pulling low,
one by releasing.

Require correct service for **every** fixed
delay assignment 0–2 between the six sinks
and all listeners. Treat the digital bus as
one shared line with separate propagation
from each source to each tap. Include earlier,
later and self taps. Keep all START traffic
over before the first pulse. Include complete
normal release and BUSY comparisons even in
a timing failure. Compare with fresh small
digital runs under the above limits, then
derive sharp limits for the additive plan.
Look for a useful interface for changing a
function *and* the time paid to implement it.

## Pilot

* `fold-pilot-01` passed a relative output
  path twice to Icarus. With an absolute
  path `02` ran seven parity cases in a
  single connected simulation per delay
  layout. `03` opened its hex files as
  characters instead of bytes. `04` read
  the same files in binary mode. Every
  public sample, drive, BUSY, host reply
  and result agreed with a calculation
  from the address alone. The fifth pulse
  is the independent marker.
* At uniform delay two, input 63 gives
  marker 896, raw sample 1798, reader
  finish at edge 1802. The table finishes
  much later, at 2465. At zero delay,
  input 0 gives 0. Moving just the tap from
  port 4 to port 6 to **three** gives 1.
  Input 1 gives 1 on both networks by the
  same calculation. The slipped trial
  completed normally.

The [installer](../../scripts/collective/fold.py)
does no lookup on the address. It compiles
the table once. Arm each wait only during
its own part of the exchange. Address
bits enter separately on the START
commands. Every port has one tap from
each of the six drivers, including itself
for a driver. No other signal nets besides
the timing, power and host connections.

`fold-unit-01` checked the physical bit of
each of the 64 possible edits, ownership of
all 64 START vectors, the 64 × 729 critical
lag tuples, and each late address. One edit
changes one enable bit at port 5. Replacing
that image still requires uploading it.
`fold-source-01` passed eleven source runs
including a 3-bit comparison, a one-bit edit
of its decision on a tie, a late tap which
breaks the tie, a late tap which is hidden,
the earliest and latest table cells, parity,
a mixed table and constant low. This uses
the executable Lean bank. Digest over
the 964,964 simulated chip clocks
`92059bd34c9cc4067318695795a0d564009f1434dc0dc1976bb5392c27f7039d`.

Try these [eleven cases](../../scripts/collective/fold_pins.py)
with the same executable source and the
existing RTL and gate comparisons,
up to ten minutes per backend. Retain
the wrong result as a required control.

### One more tick fixes a bit at one

Let m be the marker's delay into the
reader. Let p be the sum of four delays
on the way into the table and the one
from the table to the reader. The read
offset relative to the arriving waveform is

    14 × (x XOR 47) + 10 + m − p.

All 42 fixed independent taps cost
zero to two ticks. Thus 0 ≤ p ≤ 10.
The offset within the chosen entry
is 0–12 inclusive. One pulse instruction
plays two entries. The first gets 14 ticks.
The second gets 13. The last tick of the
row restores the first entry. This is why
the one unused tick matters.

Allow m up to **three**. The only way to
use that last tick is m = 3 and p = 0.
An odd physical slot then reads its even
partner. In logical order this means
forcing bit zero of x high. Across **any**
table that is an exact substitution,
including the case that its effect is
invisible. Changing the intended tie at
2 to a win and shifting that tap can give
the same RX bit. They need not agree for
every address or on the other pins.

[Time](../../Pinwheel/Collective/SingleBusTime.lean)
proves this formula. [Calendar](../../Pinwheel/Collective/SingleBusCalendar.lean)
proves that the first low in each reserved
interval is the intended pulse. It resolves
every path, even from an output back to its
own input. Both arguments assume the proposed
drives. [Program](../../Pinwheel/Collective/SingleBusProgram.lean)
checks instruction legality, the 66-word
cost and independence of all but one program
from the predicate. Local `fold-six-proof-01..03`,
standard axioms. `fold-proof-01` was already
used by the earlier folded product. The
runner refused that name before building.

### Connected replay

`fold-pins-01` at `704f04d3`, 375.12 s.
Eleven cases, 964,964 chip edges **each**
on RTL and the guard-03 functional gate
view. The script partitions the seven
ports, checks every edge against the
simultaneous Lean execution and resolves
all the recorded drives again. Same trace
digest as `fold-source-01`. Both result
digests are
`db36d5605d6584d7ecb59da92c7659b53bc20deb430eacf34bb96f29f46eb65d`.
Keep the raw evidence and its protected
[gate inputs](collective-protocols.md#replay)
locally. From a clean checkout with the
[toolchain](../development.md) installed,
choose new tags.

```sh
python3.12 -B -m unittest test.test_collective_fold
python3.12 -B scripts/check-collective.py --tag fold-source-example --source-only --suite fold_six
python3.12 -B scripts/check-collective.py --tag fold-pins-example --suite fold_six
```

The last command runs RTL. Add `--netlist`
and `--models` with the protected inputs to
include functional gates. The receipt binds
its own source identities and untracked
digital outputs. No physical measurement
is inferred.

### One rule for a shared boundary

Start with no bits received. The proof of
the repair asks for a zero in the unused
part of the receive word. The sensor proof
tracks only valid bits. [Cut](../../Pinwheel/Collective/SingleBusCut.lean)
shows these accounts agree at an empty
fetch, using an invariant of the Ready
step. This lets a reader combine a sensor
wait and receive with the repair's silent
stream or a series of pulses.

[Finish](../../Pinwheel/Collective/SingleBusFinish.lean)
checks the last busy edge and retained
contents. [Pages](../../Pinwheel/Collective/SingleBusPages.lean)
runs all 32 table rows by induction,
including the exceptional return to the
first value. These are local rules for
installed programs. Local `fold-six-proof-04..06`,
standard axioms. It remains to connect
the seven runs and discharge their
assumptions about inputs.

### Close the loop

[Roles](../../Pinwheel/Collective/SingleBusRoles.lean)
follows each installed image through its
last busy clock. [Pins](../../Pinwheel/Collective/SingleBusPins.lean)
uses the [replay sampler](../../Pinwheel/Collective/BankPins.lean)
to resolve the bus from actual drive enables.
Every enable comes with a low level. The
other outputs are off. The other input reads
high. All five waiting intervals have width
at most 232 ticks and the last delay counter
can start at 254.

[Closed](../../Pinwheel/Collective/SingleBusClosed.lean)
uses the same feedback rule as the
[two-wire vote](../../Pinwheel/Collective/ReplayCircuit.lean).
`solve` establishes existence, uniqueness
through any horizon, the wire and busy
traces, terminal phases and saved bits.
`correct` covers every table, input and
assignment of 0–2 to all 42 delays.
`first_bad` and `fails` extend the marker
tap to three. They characterize the exact
wrong answers on a network where all seven
chips still reach COMPLETED.

The reader has finished by edge 1802
(1803 allowing the extra tick). At state
1804 it holds exactly one queued bit
and no partial bits. At state 2466 even
the last sender has finished. State t is
just before edge t. Take the certificate
through state 2480 for comparison with
readout. The theorem starts at runtime,
generation one, installed images, free
devices, simultaneous START at tick 90,
otherwise idle with no RELEASE. The
separate cold trials also exercise the
loader, serial traffic, readout and RELEASE.
Local `fold-six-proof-07..09` checked,
including `#print axioms` at 09, standard
axioms only.

### Three ways to break a tie

From the root with Python 3.12, Icarus and
the pinned Lean toolchain, run the five trials
together or supply your own truth table.
Take off `--prove` for RTL alone. In the input
string port 0 gets the rightmost bit. In the
truth table bit zero is the answer for 000000.

```sh
python3.12 -B scripts/demo-programs.py --fold --prove
python3.12 -B scripts/demo-programs.py --fold 010010 --truth 0080c0e0f0fcfcfe --prove
python3.12 -B scripts/demo-programs.py --fold 010010 --lag 0 --marker 3 --prove
```

`--lag` sets the common tap delay. Override
only the marker to the reader with `--marker`.
For the timing pair set `--lag 0` and move
`--marker` from two to three. The other taps
also matter. Try the default lag of two with
the same late marker to see the error vanish.

`show-fold-six-01..03` passed on connected
RTL with generated kernel checks for the
images, counts, wiring, pulses, raw sample
time, busy deadlines and retained bit.
The tour at 02 ran 438,620 chip edges
in 6.6 s, 7.7 s including warm proof.
A previous `show-fold-01` name was taken
and the driver refused to reuse it.
`fold-unit-02` passed five tests.
`fold-compare-01` matched four of the five
complete traces with the RTL/gate comparison.
The new safe edge case delays the marker only
at the reader so the failure changes just one
tap. The earlier safe edge case delayed it
at every port. They agree on all quoted
timings and bits but have different input
histories. No new gate claim for this variant.

### Page comparison

Compare the new one-wire editor with
Python on each of the 64 inputs at each
of 12 delay pairs. Add the four other
presets on all inputs and every single
square edit. 1,088 browser model runs,
18,895,296 chip ticks in one local partition
under the finite comparison limits. Include
every word, sample time, selected address,
busy deadline and answer. Separately compare
pin histories through state 2480 with the
connected RTL trials above. Exercise the
proof and exported Python for the same
edits under the short showcase limits.

The [one-wire editor](../programmability/index.html#fold)
assembles and interprets the words. The
formula and the address have no path to
the result except through those words
and START counts. Use the arrow keys
inside the table and Enter to change
one square. Inspect an enable in its
64-bit instruction and all 28 ticks of
a pair. The arrow marks the read and the
outline follows the movable trace cursor.

* `show-browser-20` caught an attempt to
  display repair crew data for the new
  table. 21 passed after isolating the
  controls. Inspection showed a missing
  wire color. 22 checks the visible bus,
  arrow keys, 69 excerpts, 60 distinct
  Python files, the seven viewport widths
  and all 2,187 vote layouts offline.
* `show-fold-grid-01` passed all 1,088 cases.
  `show-display-fold-01` checked the pins
  of the three command-line runs and
  earlier short route. `show-fold-author-01`
  ran the seven new edits as separate
  commands with RTL and proof.
  `show-display-fold-02` matched all 2,481
  pre-edge values of each drive enable,
  raw input and busy signal per device and
  the four displayed trace windows in each
  of these trials. `show-fold-export-01`
  ran the seven exported Python files as
  separate programs. Each matched the
  command's answer and complete trace
  digest. The log names the corresponding
  local `bench-*` pin directories.

```sh
python3.12 -B scripts/check-program-display.py --fold-grid
python3.12 -B scripts/check-program-display.py build/collective/NAME
```

Use a completed demonstration directory
for NAME. The comparison uses Node.js.
The page itself just needs a browser.

## Is 28 clocks necessary?

Keep the healthy one-wire question, six
START bits, one RX bit, constant control,
one time lookup. Separate two costs.

* With two independent paths, a late
  marker and an early table move the
  sample forward. Reversing those roles
  moves it back. Count every attainable
  integer displacement, including the
  endpoints. Ask when **one** rule can
  use a given schedule, then when **all**
  rules can use it. Allow arbitrary tag
  ordering, arbitrary shapes of the two
  paths and a waveform programmed for
  each rule. No compensation based on
  measuring the individual delays.
* With a fixed pulse layout and only two
  independent answer bits per pulse, is
  32 words minimal? At this width can
  the final clock of each word carry
  useful information? Look for a proof
  that allows uneven row widths. Keep
  this separate from encodings that
  also change durations, add pins or
  vary the addressing network with
  the predicate.

Try giving both answers 13 clocks per
pair, plus the compulsory return clock.
Give bit zero weight 13 and move all
other weights in multiples of 27. Keep
the 28-clock program and its counterexample.
Compare both designs on the same rules,
six independent delays, exact instruction
words, wires, launches and readout. Check
the new failure at a late marker. Use
the same proof, small digital and finite
budgets as above. Any broader changes to
the demonstration depend on what this buys.

### Exactly when can two clocks share an answer?

[Intervals](../../Pinwheel/Collective/SingleBusIntervals.lean)
gives a compiler and its converse. Translate
the least displacement to zero. For maximum
lag D, each of h independent signed terms
then contributes either d or D−d, where
0 ≤ d ≤ D. They attain **every** integer
in [0,hD]. Fix the earliest offset p(x) of
each input. A rule f is realizable by one
sample on a freely programmable waveform
if and only if

    |p(x) − p(y)| ≤ hD  implies  f(x) = f(y).

The compiler takes the union of the windows
for which f is true. On an overlap the labels
agree. Conversely one physical instant cannot
give two different answers. Fixed delays may
differ between two executions. No assumption
about adversarial changes within one execution
is needed.

If f can be anything, the windows must be
disjoint. Divide the offsets relative to their
common lower bound by hD+1 and round down.
These indices must all be distinct. So n
bits require a **span of at least**
(2ⁿ−1)(hD+1) clocks between earliest offsets.
Uniform spacing attains the bound with a
free waveform. On Pinwheel, restoring the
first value adds a further constraint.

### Six bits at two ticks is sharp for two bounded waits

[Capacity](../../Pinwheel/Collective/SingleBusCapacity.lean)
lets the two final waits each receive an
arbitrary input-dependent event in a fixed
window of span at most 254. The table side
may additionally vary one stream count
between zero and one, costing at most 513
ticks of variation. Common fixed offsets
cancel. The difference can have span at
most 254 + 254 + 513 = **1,021**. This
generously allows all of each wait's range
for encoding even if some must absorb lag.

With h ≥ n, seven inputs at D = 2 would
require 127 × 15 = **1,905**. Six at D = 3
would require 63 × 19 = **1,197**. Six at
D = 2 need at least **819**. The 28-clock
pair uses **882**. `Intervals.sharp` proves
the bound and the six-bit instance. It
concerns the single translated waveform
with fixed addressing, h independent signed
delays, a single sample and the stated final
waits and stream. Retiming, correlations,
unbounded waits and extra samples can change
the problem. Local `fold-six-proof-10..11`,
standard axioms.

### Thirty-two pulses force a lost clock in each word

[Storage](../../Pinwheel/Collective/SingleBusStorage.lean)
lets each possible sample time use a
programmed level bit or a fixed idle high.
Each address needs its own bit. Otherwise
a rule that distinguishes those addresses
could never be programmed. For 64 answers
there must therefore be at least 32 pulses
with two independent levels each. At equality
those first choices exhaust the bits.
Every sample in one input's window must
use the **same** bit, since all the others
are already committed to other inputs.

In each pulse both levels need 13 consecutive
ticks. The copy of the first level at the
very end is isolated by the second level
and the next word. It cannot contribute to
either group of 13. So every word costs at
least 27, even with arbitrary permutations,
unused portions and independent choices of
durations at design time. Total ≥ 864.
Local `fold-six-proof-12`, standard axioms.

Keep this distinction visible in the editor.
Try 27, 28 and 29 clocks per word. With 14
usable clocks in **both** phases, 29 should
tolerate the marker slip even if every
other tap is still allowed to vary over
0–2. That would be sharp for the extended
contract. Count any extra delay before the
marker and host service and check release.
Use the same seven chips for all three.
Require all original trials and the generated
checks to replay at the original settings.
Screen every setting against independent
predictions. Allow the same short proof and
replay budgets per setting, and up to ten
minutes per backend for a joint RTL/gate
comparison of at most one million chip
clocks.

### A timing edit repairs the same truth table

Let w be clocks per pulse and a the time
before its second level. The start of
logical slot k is now

    P(k) = w floor(k / 2) + a (k mod 2).

Use P(2ⁱ) as owner i's shift. The marker
and table use opposite signs. The sample
offset equals P(slot) + 10 + m − p where
m is marker lag and p is the sum of the
five data lags. All 42 fixed integer tap
delays can vary independently from 0 to 2,
with m optionally reaching 3.

| w | first / second / return | marker base | table base | reader wait from marker contact | table ticks | reader complete by | all complete by | run through |
|---|---|---|---|---|---|---|---|---|
| 27 | 13 / 13 / 1 | 672 | 904 | 876 | 864 | 1772 | 2410 | 2416 |
| 28 | 14 / 13 / 1 | 672 | 904 | 900 | 896 | 1804 | 2466 | 2480 |
| 29 | 14 / 14 / 1 | 680 | 920 | 931 | 928 | 1851 | 2537 | 2544 |

State numbers in the Ready model, START at
90. The last column is the chosen observation
horizon. Each reader stores one ordinary RX
bit. All seven devices complete. No polling,
new wire, additional row or new primitive.

At m = 3, p = 0, the 27-clock program
reads x XOR 1, the 28-clock program reads
x OR 1 and the 29-clock program reads x.
In **every other** allowed case all three
read x. The readout is wrong exactly when
the selected address changes the rule's
value. [Closed](../../Pinwheel/Collective/SingleBusClosed.lean)
proves this for every input and table,
including existence and uniqueness of the
closed Ready execution. See `fails`,
`repaired` and `only`. Local
`fold-six-proof-13..21`, standard axioms.
The prior generated `show-fold-six-02/Check.lean`
also passes unchanged as `show-check-fold-pitch-01`.
Physical margins and the correspondence of
the uploaded implementation remain separate.

### The exact price of protecting one more edge

[Packing](../../Pinwheel/Collective/SingleBusPacking.lean)
connects the table to the lower bound. With
an ordinary marker every displacement 0–12
occurs. To get z ≤ 10 put 10−z ticks of lag
on the data path, at most two on each of the
five legs. For z > 10 delay only the marker.
Allowing 3 on that one tap adds exactly 13.
These are fixed boards, one per displacement.

`Storage.minimum` gives both witnesses and
lower bounds. For every rule, the least
total duration with **32** two-level pulse
rows at fixed positions is 864 for the
original contract and 928 for the extended
one. The lower bound allows arbitrary
assignments of values to level bits, different
addresses and unequal row lengths. In
particular no reshuffle of the 28-clock
programs' answers can cover the extra edge
for *all* rules. `Storage.installed` ties the
witness to the actual sampled bit. The proof
fixes the form of the storage, the one-sample
observation and the six independent lags.
It gives no global minimum on chips, total
latency or instructions for a specific rule.
Local `fold-six-proof-22`, standard axioms.

For the editor, check the stronger user
question as well. For **my** rule which
inputs admit a wrong answer over the whole
delay box? Compute this list before replay.
Check that it is exact and attach a
concrete failing board to every entry. Rank
the three schedules for a known input, then
for all inputs, keeping the original default.
Use the same small budgets.

### Which inputs can my program get wrong?

[Select](../../Pinwheel/Collective/SingleBusSelect.lean)
gives a decision procedure. For each allowed
x compare f(x) with f(x XOR 1), f(x OR 1)
or f(x), according to the width. No timing
search. The list of differences is **exact**.
The same board with marker lag 3 and all
other lags 0 witnesses all the failures.

`choose` uses the first empty list, once
before uploading the images. `fastest` and
`safe` prove that among these three programs
it minimizes table time, both worst-case
deadlines and the host reservation subject
to correctness on the chosen domain. For
the comparison of two three-bit integers,
17, 19 and 18 considered separately need
27, 28 and 29 respectively. One fixed
program for all inputs needs 29.

In fact **28 never wins on all 64**. If
forcing bit zero high preserves the answer
for every input, both members of each pair
have the same answer, so flipping bit zero
also works. The 28-clock choice matters
for restricted domains, or if minimizing
the number of exposed inputs at a fixed
budget. Local `fold-six-proof-23`, standard
axioms. This choice ranks the three programs
only. A compiler allowed to specialize the
entire algorithm to a restricted domain might
even emit a constant.

### Try a failure and a timing repair

Open the [one-wire editor](../programmability/index.html#fold).
The comparison has four exposed inputs at 28
clocks, 0, 18, 36 and 54. Choose **Show a
failure**, then **Fix timing**. The chip now
gets the right bit under exactly the delays
that made it wrong. The START counts, wires,
number of instructions and host work are the
same. The instruction contents and the time
of service change. Try parity or edit a square
to see the list change.

```sh
python3.12 -B scripts/demo-programs.py --fold --prove
python3.12 -B scripts/demo-programs.py --fold 010010 --lag 0 --marker 3 --pitch auto --prove
python3.12 -B scripts/check-collective.py --suite fold_pitch --tag FRESH
python3.12 -B scripts/check-program-display.py --fold-grid 29
```

The [Python](../../scripts/collective/fold.py)
method `rule.fastest()` checks a whole rule.
Pass a known domain of inputs to narrow that
question. The default width without auto is
still 28. Set it explicitly to 27, 28 or 29.
The [pin check](../../scripts/collective/fold_pins.py)
uses a separate calculation, including the
return clock. Pass the [preserved gate
inputs](collective-protocols.md#replay) to the
third command for the optional comparison.

* `fold-width-unit-01..02` passed seven tests.
  186,624 calculations over three widths, 64
  inputs, five independent lags 0–2 and the
  marker 0–3. No simulator for that count.
* At `853e2b2c` the new `fold-pitch-pins-01`
  ran 11 cold trials on 27 and 29. Executable
  Lean bank, RTL and zero-delay functional
  gates agreed, including every busy and drive
  check. 965,412 chip edges per model. Shared
  result digest `a481a8e722b7593b9b2455b4cbe69d72c7509e3cc67dcad667e107c86decd5dd`,
  383.616 s total. The 27-clock
  comparisons on inputs 18 and 19
  reversed the expected answers. Both
  reversed back at 29. Input 17 illustrates
  a different address returning the right bit.
  `show-fold-pitch-quote-01` also checked all
  22 installed cases across both suites as
  Lean instances, with a literal delay matrix.
* `show-fold-pitch-01` passed the seven-case
  tour. 614,068 directly connected RTL chip
  edges. 8.7 s here, 12.7 s with warm proofs.
  `show-fold-pitch-audit-01` compared all fields
  of the five old rows and matched six of the
  seven whole traces to bank runs, with the
  same safe marker difference described above.
  12,468 / 12,532 / 12,596 elapsed clocks
  from cold, 21,811 active port clocks each.
* `show-browser-23` exercised the editor offline
  at seven widths, 72 excerpts and 63 distinct
  exports across the demo. `show-fold-grid-W-01`
  checked 1,088 model settings per width W.
  `show-fold-author-02-63..72` and
  `show-fold-export-02` matched all ten edited
  CLI trials with proofs and the corresponding
  exported Python files, 876,792 edges per path.
  `show-fold-auto-01` passed three choices and
  three argument rejections. The high bit alone
  needed only 27. `show-display-fold-pitch-01..03`
  compared the browser traces and pins against
  the tours, edits and automatic choices.

Repeat the original eleven comparisons with
`--suite fold_six`, same one-million-edge and
ten-minute limits per backend, and recheck
the saved proof examples. Preserve all the
old receipts separately.

At `29122393`, `fold-pins-02` passed
`fold_six` in 420.117 s with identical RTL
and functional gate results. `fold-pins-again-01`
checked both against the original. Same design
and model files, 964,964 chip edges per model,
same 11 trace identities and every prior row
field outside partition records, with four
added fields about timing choice. Full trace
digest `92059bd34c9cc4067318695795a0d564009f1434dc0dc1976bb5392c27f7039d`.
`show-fold-recheck-01` rechecked the ten
original Lean examples against their hashes.
Three altered copies failed at the intended
proposition. They omit address 18, prescribe
width 28 for all inputs and claim RX zero for
the wrong-answer run, respectively.

The [next test](collective-two-wires.md)
asks if the *same images* still work with
two voting banks on the board.
