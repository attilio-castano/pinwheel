# Can one completion time solve a position in a cyclic graph?

## Experiment

On `codex/collective-protocols` at `a3f433a0` try something
stronger than a delay line. Take the [seven-clock retimer](collective-serial-alignment.md)
and sink all three outputs on a release pulse of its phase
counter. An edge to a second guard now conveys a veto exactly
one strobe later. Let these vetoes feed back around an
arbitrary directed graph. Keep the same Ready words throughout.

Take a finite directed graph with m vertices. At vertex v
a player moves to a successor and the other player takes a
turn there. A player without a move loses. An infinite path
is a draw. A player who can force a win wants the shortest
guaranteed win and the opponent wants the longest possible
delay. Can every vertex learn **both the outcome and the
duration** with a single timestamp at its own guard? Include
private permissions on each vertex. If any owner withholds
permission, remove the vertex and all moves to it. Every
owner's input should be local to that vertex.

The underlying mathematics has precedents. See
[Boros et al. on remoteness](https://arxiv.org/pdf/2311.02685#page=2)
and [Winning by Numbers, §4 and Theorem 6](https://orca.cardiff.ac.uk/id/eprint/180038/1/CR-Winning_by_Numbers.pdf#page=12).
Reversing game edges gives an attack graph for abstract
argumentation. Loss, win and draw correspond to in, out and
undecided in its grounded labeling. Finite remoteness plus
one gives the min-max explanation number. No new solution
concept is proposed. The question is what the pins compute
and how little a reader needs to observe.

### Hypothesis

Start every position at x₀=0. At each strobe compute

```text
x(t+1,v) = allowed(v) AND NOT (OR over v→w of x(t,w)).
```

For an allowed vertex of finite remoteness d, predict that
it alternates 1,0 starting at sample 1, then becomes constant
from sample d+1, at one for a loss and zero for a win.
A drawn vertex should alternate forever. A withheld vertex
stays at zero. If every finite d is below m, N=m+1 samples
should give the following complete code from just H, the
number of ones.

| Position | H |
|---|---:|
| Withheld | 0 |
| Win in 2k+1 | k+1 |
| Draw | ⌈N/2⌉ |
| Loss in 2k | N−k |

This would use every available count exactly once over the
possible outcomes. Try proving it for finite graphs including
loops and ties. Seek a sharp sample bound for this readout.
Test against independent retrograde analysis, which begins
with the terminals and resolves a position when one loss or
all wins are known. Cover all directed graphs on up to four
labeled vertices and all induced active subsets there.
Include nontrivial cycles, long paths, branching games
and changes of one permission.

### Physical hypothesis

One TX at period eight pulses the shared strobe on selected
symbols only. Tie its data pin to its own strobe pin in
enable mode. At the same tick each D tests its input and
the strobe. Each D uses low duration four with all its
outputs sinking, high duration one with all released,
and requires both inputs high. An event should leave all
three pins low at offsets four through eight and otherwise
released. Arm at least two clocks early so that on the first
sample every guard is already waiting. Give every guard N+1
credits. No data-dependent host decisions.

Give each successor a separate physical output per receiving
net. Use no more than three nets per chip. Multiple readers
of the same wire are allowed. Tying two different buses to
the same output would silently join those buses. Limit the
direct implementation to at most three incoming game edges
per vertex. Private sources can sink the corresponding
vertex's input on the test clocks.

Run N strobes at spacing eight. Then suppress every other
strobe. At spacing sixteen all the old vetoes should expire,
even on self loops. Require every owner to release its
permission line for clearing. Every unfinished guard should
then hit on every remaining strobe. The first clearing
strobe is at offset 8(N+1) from the first data strobe.
Predict BUSY falls at

```text
first + 8(N+1) + 16(N−H) + 4.
```

This would give a common way to stop arbitrary veto networks
and to measure their accumulated activity. Try the general
time-varying case as well. Ask what programs can be built,
what combination of fan-in and fan-out is legal and where a
smaller additional primitive would matter.

### Checks and limits

Use the [local budget](collective-protocols.md#initial-allocation).
Run one main search or simulation at a time, under two million
live cases per partition. Start with math and pulse models,
then use fresh simultaneous source probes within two million
chip edges. Compare the isolated 7 and 8 clock assumptions,
initial timing, first and last hits, pad, faults and host
releases. Record chosen cases and budget here before a
selected RTL and guard-03 gate replay. Charge the host ports,
boot, clearing, device and pin counts. Compare the distributed
calculation with sending the change to a controller, with
ordinary graph propagation and with general logic. Keep all
timing synchronous and distinguish logical checks, simulation
and physical implementation.

## A count can be a lossless recording

This holds beyond graphs. Let F be **any** order-reversing map
of m Boolean coordinates. Start the orbit at zero. Observing
one coordinate for m+1 updates, keep only its number of ones.
That integer determines the same coordinate at **every**
nonnegative time, including after the observation stops.

[Remoteness](../../Pinwheel/Collective/Remoteness.lean)
checks the key facts. F reverses each inclusion so x(t+2)
lies between x(t) and x(t+1), regardless of which direction
they are ordered. Once two consecutive values agree on a
wire, that wire is fixed forever. Each wire is thus either
always zero, alternating, or alternating until two equal
values. Write d for the time when x(d) and x(d+2) differ.
For such a wire x(d+1) is its first permanent value. A
change at d+1 requires a change on **some** wire at d,
since the two inputs to F must differ. This forces d+1
distinct coordinates, even with fully nonlinear gates.

[Code](../../Pinwheel/Collective/RemotenessCode.lean) and
[Recover](../../Pinwheel/Collective/RemotenessRecover.lean)
check the table and `recover`. For N=m+1, zero, alternation
and the m possible change indices use every integer from
0 to N. For larger N the same formulas still decode the
count. The bound is sharp for an observer given just this
wire's values and the width. In an m-stage chain the first
coordinate is updated to true and each subsequent one to
the complement of its predecessor. The last coordinate
agrees with an independent self-inverter through m updates,
then diverges. This lower bound even allows storing every
observed sample. The observer is not given the map F.

### What the count means in a game

[Play](../../Pinwheel/Collective/RemotenessPlay.lean) defines
a win bound recursively by choosing a legal move and
covering *all* legal replies. Loss allows every first move
and requires a bounded win after each. In a game the
computation is an AND of vetoes, so it reverses order. At
even time 2k+2 a one is exactly a forced loss in ≤2k
moves. At odd time 2k+1 a zero at an allowed position is
exactly a forced win in fewer than 2k moves. The initial
odd time has no wins. Thus the change index d is precisely
the minimax remoteness. Odd d means win, even d loss.

[Strategy](../../Pinwheel/Collective/RemotenessStrategy.lean)
checks `score` against **every** duration bound. A vertex
with positive finite label has a legal successor with
label exactly one smaller. The label zero denotes a
terminal. At a draw, no allowed successor loses and some
successor is again a draw. Either player can avoid a loss
by staying in that region or taking a win if offered.
These are theorems about the synchronous recurrence.
The physical implementation needs the additional timing,
wiring and budget checks below.

### Stress the timing and the topology

The release window in phase coordinates gives exactly five
ticks of sink on the measured outputs. Hence the veto from a
data strobe should survive delays from zero to four clocks
at the next strobe. Arm at the first strobe minus six for
initially clear wires. For an initially set bit try the first
strobe minus one. Both choices should work throughout this
range. Try a five-clock delay on a self loop and a changed
launch. Look for an accepted legal count representing a
wrong outcome. Private offers presented on the strobe should
have six clocks of slack on that wire. The common strobe
itself is synchronous.

At every step audit actual net sharing. If a pin appears
on two sampled lines, require both lines to contain the
same physical taps. Allow different delays at each reader.
Keep the clock and local veto buses disjoint. When observing
an internal bit through an extra receiver, allocate a spare
output if one exists. Use a single level of NOR logic per
step. A bare incidence table can hide the cost of copying
a signal to more than three distinct receiving buses.

## First circuit and comparison

[Strobe](../../Pinwheel/Collective/Strobe.lean) and
[Window](../../Pinwheel/Collective/StrobeWindow.lean)
derive the five-tick pulse from the installed word and
the Ready steps. [Clear](../../Pinwheel/Collective/StrobeClear.lean)
checks the last fetch and return to idle.
[Board](../../Pinwheel/Collective/StrobeBoard.lean) composes
all vertices on an arbitrary changing rule. Its contract
supplies initial launch, the sampled Boolean update on the
wire values, a quiet interval between strobes, release for
clearing, halt and no restart. It proves the phase invariant
for every vertex then all completion times. The clearing
proof handles guards still running at the same time as
others are idle.

[Retrograde analysis](../../scripts/collective/remoteness.py)
agreed with the count decoder and the neighboring labels
in 1,052,740 directed graph and permission pairs through
four vertices. Only the mathematical algorithm runs in
this exhaustive check. [The pulse model](../../scripts/collective/veto.py)
predicts waveforms without a game solution, including the
one-tick last fetch. [Pin cases](../../scripts/collective/veto_pins.py)
then check every pre-edge drive, packet, clearing contact
and timestamp.

Replay `positions`, `position_controls` and `pulses`
from 13 source cases on RTL and guard-03 functional gates.
Budget 500,000 chip edges per model, one runner at a
time and four simulator processes at most. Require identity
on all 445,722 edges plus passive bus consistency, predictions
and host releases. In particular check the following.

* On 0→∅, 1→0, 2→{0,3}, 3→2 expect durations 0,1,1,2.
  Withhold vertex 0 at just one supplier, keeping all
  starts and clocks. Expect a new terminal and two draws.
  Repeat with four clocks on vetoes and six on the owner
  inputs. Check a 64-vertex path with all labels 0…63.
* A deliberately hot start at the self-loop in a two-node
  graph should give count 1 instead of 2. The command
  change here is a **five-clock** shift. The node is first
  eligible one tick before the strobe instead of six.
  Expect plausible wrong counts with a five-clock veto
  delay and a seven-clock owner delay too.
* Test two nonzero initial states on a nine-node directed
  ring over 18 strobes. Compare the RX recording against
  the total-hit readout. Expect different histories but
  identical counts of nine everywhere. Also vary local
  permissions over 72 steps. There is no standing game
  interpretation in that last case.

## From public pins to game values

The transmitter sends `1` N times followed by `01` N+1 times.
All owners send N choices then ones through the end.
[Pulses](../../Pinwheel/Collective/StrobePulses.lean)
checks both the clock and data pins of the duplex Ready
instruction. Shorting them in enable mode deletes just the
chosen strobes. Samples at the start of each deleted
slot and between all slots are low. The next symbol records
the return bit at the previous strobe plus five clocks.

[Wires](../../Pinwheel/Collective/StrobeWires.lean) supplies
the missing implication to `Board`. Each raw input is the
actual shorted clock together with a resolved wire of
arbitrarily many permissions and vetoes on specified pins.
The delays of individual contributions can even change
between samples within the stated limits. The five-tick
veto expires between clearing strobes. Every unfinished
gate therefore spends one credit on every clearing strobe.
[Game](../../Pinwheel/Collective/StrobeGame.lean) proves
`Wires.solves`. There is a falling BUSY edge after clearing
begins. For **any** such observed fall the decoded value
solves that position at every minimax horizon and recovers
its bit at every time in the mathematical orbit. This needs
a constant joint permission per vertex and a cold start.
The changing-permission and arbitrary-seed result is
`Wires.read`, which gives just the number of updates to one.

The execution assumptions include accepted starts, program
words, no restart in clearing, a supplied TX ledger with
space for all RX replies, complete synchronized Ready step
histories, and the specified inputs. These theorems do not
construct host schedules, prove net routability, or model
propagation physics. The separate script checks those
digital transactions and that a given output never drives
two different nets. A vertex with many predecessors needs
enough physical copies for their distinct veto wires.
Three suffice in all the digital tests, including any
private return tap.

### Digital result

All 13 cases passed RTL and guard-03 functional replay.
The first data strobe has index 344 after boot. Each
owner and the clock use the same TX word with different
contents. Each vertex uses just its tested stream and halt.
Counts below include boot and release in wall time and
sum commands over the parallel ports.

| Case | Chips | Bits per transmitter | Wall clocks | Commands | BUSY fall indices in vertex order |
|---|---:|---:|---:|---:|---|
| Four positions, all permitted | 7 | 17 | 1,970 | 44 | 396, 460, 460, 412 |
| Same, second owner withdraws 0 | 7 | 17 | 1,970 | 44 | 476, 396, 428, 428 |
| Withdrawal at maximum stated delays | 7 | 17 | 1,970 | 44 | 476, 396, 428, 428 |
| 64 in a chain | 65 | 197 | 3,522 | 334 | 876, 1900, 892, 1884, … |
| Two ring starts | 10 each | 56 | 2,242 | 54 | 644 everywhere in both |
| Nine positions, 72 changing permissions per owner | 14 | 218 | 3,522 | 115 | 1,892 on vertex 0 |

The four-position outcome changes exactly as predicted.
The chain recovers every duration from 0 to 63. On the two
rings the recorded wire distinguishes starts even though
**all** the completion times coincide. The changing
example gives counts 12,60,13,59,14,24,13,2,7.

All three fault controls returned legal commands and
well-formed counts. The premature seed at the self-loop
turned a draw into a reported win in one. With a five-clock
veto delay a draw and a one-move win both became losses
in two. With a seven-clock permission delay the withdrawn
graph reported exactly the original all-permitted labels.
A check on the timestamp format alone cannot catch these
errors. This comparison has no analog timing or physical
frequency conclusion.

### Why use this?

A static game on a controller admits a linear worklist
algorithm in vertices and edges. If that controller already
knows the wiring, each private owner can just send it a
single bit for a static decision. This experiment sends
3N+2 bits per owner, spends O(N) strobes and uses a port
per device. Its saving is elsewhere. Each vertex obtains
its own result with one local time observation, no queue,
no counter of unresolved neighbors, no vertex identifiers
in flight and no central party distributing answers.
Its local program, observation size in timestamps and
number of input pins are independent of the number of
successors. The wiring, synchronized clocks and duration
range carry that cost. For the mathematical distinction,
even the logical *trace* needs just one such observation.
A graph exchange in general, or an arbitrary seed, does
not have this property.

For a static use the owners could instead hold one bit
throughout and release on a common clearing signal.
A host and pin schedule for that optimization would need
a separate check. A conditional broadcast enabling a
**negative** input test on the same strobe suggests a
different use for these gates, namely propagating all
live paths in a changing graph.
