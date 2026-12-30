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
