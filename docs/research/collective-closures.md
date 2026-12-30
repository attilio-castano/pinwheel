# What if a permission is used twice?

Opened at `4f7eacde` while developing
[the two directions](collective-turnaround.md). In that
experiment unwanted immediate feedback has to be
excluded. Here try **requiring** it. Each label grants
access to a connection for seven clocks. Spend the same
grant once on an outward pulse and again four clocks
later on a return pulse. Can this compute an entire
deductive step on a shared set of facts?

## Two uses of an incidence

Let R(a,b) say that all owners release the incidence
joining a state a to a group b. On the outward trip a
selected a pulls low every group it touches. On the
return trip let **only groups still high** respond.
Any incident response inhibits a. Read a as selected
if and only if it is free of inhibition. Expect

```text
                   F_R(X) = {a | R(a) ⊆ ⋃_{x∈X} R(x)}.
```

This involves one outward and one return test per
possible incidence. The same physical permission bit
is used on both trips. If we let I be the complement
of R, F is double derivation in formal concept analysis.
Owners can each offer some known facts. I becomes the
**union** of those facts. The board should simultaneously
find the subjects having every fact that all selected
subjects have in common. Different owners can supply the
fact for different subjects. They need never compute the
pooled context or the intermediate intersection.

The underlying representation of all finite closure
operators by their closed sets, reduced to meet-irreducible
closed sets, is classical. See D. Borchmann,
[Decomposing Finite Closure Operators, propositions 2–3](https://iccl.inf.tu-dresden.de/w/images/f/fd/Decomposing.pdf#page=4).
Here the problem is realizing that calculation with
one shared grant, then pricing a *sequence* of contexts
on a fixed apparatus.

## A sharp question about time and material

A context on a fixed state set should implement exactly
the extensive, monotone and idempotent maps. Products can
lose idempotence. Repeating a list should settle at the
least common fixed point above the seed. Determine which
maps composition can and cannot express. In particular
a trigger that leaves all d data bits undisturbed and
only sets a new flag should have a direct trade between
the number of groups and the length of the program.

Test this family with **2d data bits** in d disjoint
pairs. Set a flag z if any pair is complete. On every
seed preserve all data bits and an already lit flag.
Allow h successive arbitrary contexts, no auxiliary
state, and fixed potential incidences even though their
grants may vary at every step. Minimize both the width
of the group bank and the *union* of required taps over
time. For positive d,h predict the following.

* Every stage must preserve data. Each complete pair
  forces the flag by some stage when it alone is the
  seed. Assign it to the first such stage. Put q_j
  pairs in stage j. If each placement costs q_j·2^q_j
  incidence taps, convexity favors balanced sizes.
* Put q = ⌈d/h⌉. Predict width 2d+2^q and total static
  taps 2d+2^q+Σ q_j·2^q_j (balanced). The base 2d
  columns protect the data bits. For q assigned pairs,
  each choice of a missing endpoint from each pair
  needs its own counterexample column touching z. Try
  proving necessity even for arbitrary intermediate
  contexts, allowing regrouping, unused columns and
  different column identities at each phase.
* For d=12, one step should require 53,272 taps.
  Twelve steps should suffice with 50. Both are
  programs on 25 states. This would be exponential
  compression by time in a particular realization
  model. Ordinary logic can already test d pairs
  economically. Compare with it honestly.

## Proposed physical experiment

Use the existing duplex words and waiting streams only.
Keep a separate private data driver per owner per tap
for the first panel. Represent a false state by a sink
pulse. One guard in each direction tests **high, high**
with low and high durations both one. Deliver the
outward and return grants via the same pin 0 of each
data driver. At t=T+8j read states, at t+4 read groups.
Expect a guard hit to pull down the destination at t+4
and t+5, then expire. The return trip should reach the
next t exactly. There is no free mid-step clock.

1. Try synthesizing both bank clocks out of pins 1 and
   2 of otherwise required transmitters. Start their
   data at t−1. Low durations 1 and 3 on two drivers
   should give an intersection of release windows at
   t,t+1. A low duration of 5 on another driver should
   open the group window at t+4,t+5. Hide every other
   chance to fire, including the data boundary.
   Capture as many states and groups as possible on
   those **same** transmitters.
2. For each initially absent state launch one of its
   return guards late enough to drive the first window.
   Start all other guards early. Issue N+1 credits.
   Put zero on every permission for a blank. Then let
   permissions release. Add one timed unguarded clock
   per three state or group buses, starting its low
   drive at T+8N+2 with six lows and one high. Expect
   simultaneous clearing from T+8N+8 at period eight.
   Check every activation count against the fall time.
3. Exercise several contexts and both truth values of
   the pairs example. Try owners with complementary
   information, changing contexts, and a single private
   bit with a visible cascade. Require all transmitted
   data, all observations, timing, startup, commands
   and clearing, including the unsatisfiable case.
   Find failures with small timing errors. Begin with
   the simultaneous zero-delay model.

Keep one main search or simulator active, at most two
million live cases per partition and two million source
chip edges in the initial panel. Use the existing bank
and digital replay runners and separate tags under
`build/collective/`. Choose replays after source probes.
Use one Lean worker in development. No hardware edits.

## What the two passes buy

[ConceptStep](../../Pinwheel/Collective/ConceptStep.lean)
proves the pin equation above abstractly. Outward image
and the test that all incident groups have been reached
are adjoint under inclusion. In particular returning
and sending again cannot change the already reached
groups. A single round implements a closure. Conversely
take a column per fixed set, incident precisely at the
missing points. A missing conclusion is witnessed by
the fixed set equal to the true closure of the input.
That proves the converse, allowing arbitrary sets of
columns.

[Column](../../Pinwheel/Collective/ConceptColumn.lean)
gives an exact reduction on a finite set. For each x keep
the maximal closed sets omitting x. They are the same
meet-irreducible sets as in the reference above. Every
one must occur as a column in **any** equivalent context.
Indeed each column is closed. If a maximal set omits x,
some column must include that set and still omit x.
Conversely any excluded x can be witnessed by extending
the actual closure maximally while still omitting x.
Duplicate columns may be deleted. This also minimizes
the incident pairs for a single presentation since each
essential column has a forced complement.

### Interpolating a trace

What if we know the desired intermediate results only
on reachable inputs? Write P_i for the sets before a
step and Q_i for the sets afterward, with repetitions
allowed. [Layer](../../Pinwheel/Collective/ConceptLayer.lean)
gives an exact local criterion.

```text
P_i ⊆ Q_i                                    for every i
P_i ⊆ Q_j    implies    Q_i ⊆ Q_j           for every i,j
```

The second condition follows because each Q_j is fixed.
Conversely take the Q_j themselves as columns (the
physical incidence is their complement). This solves
the interpolation problem in one step. With a restricted
number of groups use a covering problem. A candidate
column D is legal if P_i ⊆ D implies Q_i ⊆ D for every
i. It covers a required omission (i,x), x outside Q_i,
if it contains P_i but excludes x. Pick legal columns
covering every omission. These conditions are equivalent
to implementing all the examples.

[Chain](../../Pinwheel/Collective/ConceptChain.lean)
proves that they compose along a trajectory. Apply the
tests to every successive pair, using the same group
names across time. This gives an alternative to searching
over operators on the entire powerset, and makes it
possible to charge for the union of needed taps, not
just the largest active set. It is a correctness test
and construction given the intermediate trace. It does
not by itself find a shortest trace.

A second test asks whether a new bit of storage can
unlock a computation that even unlimited rounds cannot
otherwise do. See the [one-hop ring](collective-rotation.md).

## When to repeat and when to fuse

A useful compiler test is to run a program twice. Does every
input give the same answer after the second pass as after the
first? [Loop](../../Pinwheel/Collective/ConceptLoop.lean)
and [Fuse](../../Pinwheel/Collective/ConceptFuse.lean) prove
the following.

* The fixed points of a whole pass are exactly the common
  fixed points of all the steps. Intermediates can only grow.
* If the pass always ends at such a point, a single closure can
  replace it. Conversely this condition is necessary. For two
  steps f then g the test is particularly simple.
  **The reverse order must give a subset of the forward
  result on every input.** Indeed, g∘f is idempotent exactly
  when f∘g ≤ g∘f. Commuting suffices but it is enough for the
  two orders to be comparable in the right direction.
* There is a size bound. Stop at the outward image of any one
  step, with k groups. At most 2^k intermediate values need
  to be decoded. For each possible value take the final answer
  it would decode to, then apply the whole pass again to make
  this a closed set even on unreachable values. Give that set
  its own column. This realizes the fused map when the test
  succeeds. Unreachable values could instead be omitted.
  This is a bound on abstract columns. It can be expensive.
* Even if the test fails, repeating whole passes until
  saturation finds the least common fixed point above the
  seed. Allow a number of passes equal to the number of
  initially absent positions. Each pass can use a different
  order, repeat rules or use a different extensive monotone
  transformation with exactly the same fixed points. Each
  nonfinal pass adds at least one position. No pass can
  exceed any common fixed point above the seed.

The permission tables here may change between steps. A
physical execution must still furnish the data, meet the
clock contract and provision the corresponding credits.

## Exact price of the pair trigger

The prediction above holds. [Pairs.law](../../Pinwheel/Collective/PairsLaw.lean)
proves an **if and only if** for every positive horizon h.
Node identities are fixed. The only persistent bits are
the 2d data endpoints and flag z. Compute the answer on
every seed, with no decoder and no inspection between steps.
The capacity of the group bank is w. At most t different
(node, group) pairs can be used over the **entire** program.
This allows unlimited reconfiguration within that wiring.
There is no restriction on the number of groups incident
to a node or the number of nodes incident to a group.

Write d = h b + r, 0 ≤ r < h. Let q be b if r=0,
otherwise b+1. The two capacities suffice exactly when

```text
   w ≥ 2d + 2^q
   t ≥ 2d + 2^q + (h−r) b 2^b + r (b+1) 2^(b+1).
```

| d=12, rounds h | Minimum groups | Minimum static taps |
|---:|---:|---:|
| 1 | 4,120 | 53,272 |
| 2 | 88 | 856 |
| 3 | 40 | 232 |
| 4 | 32 | 128 |
| 5 | 32 | 104 |
| 6 | 28 | 76 |
| 8 | 28 | 68 |
| 12 or more | 26 | 50 |

The minima are attained simultaneously. Exponential growth
here is the cost of compressing an easy operation into a
**single shared-incidence closure**. In conventional logic
this task has a direct linear-size circuit of ANDs and ORs.
The result prices a discipline of interaction. It gives no
such general lower bound for digital hardware or Pinwheel.

### Where the cost comes from

1. [Model](../../Pinwheel/Collective/PairsModel.lean)
   shows necessity and sufficiency of two local conditions.
   A step must never exceed the final map on *any* input.
   Also each complete pair alone must trigger at least one
   step in isolation. Indeed if every step left this seed
   unaltered the whole program would miss it. Conversely
   monotonicity ensures that the assigned step fires on
   every superset. Nothing ever erases the flag.
2. [Columns](../../Pinwheel/Collective/PairsColumns.lean)
   considers one step assigned m pairs. For an endpoint e
   present every other bit, including the flag. To keep e
   absent there must be a group touching e alone. Now
   omit z and choose one endpoint to exclude in each
   assigned pair, presenting only the opposite endpoints.
   The flag must remain absent. Some group touching z
   cannot have been reached. It must touch **each**
   excluded endpoint, since it has to be reached given
   the two endpoints of any assigned pair. Therefore its
   restriction to these pairs records the entire choice.
   There are 2^m choices and none of these columns is
   a singleton data protector.
3. [Taps](../../Pinwheel/Collective/PairsTaps.lean)
   and [Parts](../../Pinwheel/Collective/PairsParts.lean)
   avoid adding up widths. Charge z only in the largest
   batch. Charge each pair in just its assigned step.
   Charge both its singleton data taps there and the one
   endpoint per choice above. They are disjoint in that
   step, even if a group that protected an endpoint in
   another round is now helping test the flag. Different
   pairs have different endpoints. The resulting charges
   count distinct static connections. [Sizes](../../Pinwheel/Collective/PairsSizes.lean)
   uses injections and finite covers to do the counting.
4. [Convex](../../Pinwheel/Collective/PairsConvex.lean)
   sums the costs. For B(m)=2m+m·2^m the forward
   difference D(m)=2+(m+2)·2^m increases. The supporting
   line B(m) ≥ B(b)+(m−b)D(b) is tight at b and b+1.
   Summing gives h·B(b)+r·D(b) for the best data cost.
   At least one batch has size at least q.
5. [Balanced](../../Pinwheel/Collective/PairsBalanced.lean)
   assigns pair i to round i modulo h. [Stage](../../Pinwheel/Collective/PairsStage.lean)
   keeps a private singleton column for every endpoint
   and connects z to one group for every choice. Each
   such group also touches the endpoints named by its
   choice. In the absence of a complete pair one can
   choose a missing endpoint from every assigned pair,
   leaving a group unreached. A complete pair hits them
   all. Shorter rounds pad choice indices with zeroes,
   leaving unused groups disconnected. An empty batch
   has one choice and its column touches only z.
   [Budget](../../Pinwheel/Collective/PairsBudget.lean)
   accounts for all steps on these same wires.

Thus the compiler's fusion test succeeds here, but fusing
can be a very poor resource decision. For twelve pairs
the ratio is over a thousand to one in static incidences.
No such factor has been measured in physical area, energy,
latency or serial communication.

### A direct use for the feedback

The [first acceptable window](collective-options.md)
tries to remove constant states and unnecessary return
paths, sharing a wire between one actual offer and
a second signal about whether that offer is needed.

## Concrete first panel

Use a pair of owners in the small directed cases. Count
every possible incidence including ones that are fixed
by the application. The two owners of the rotation and
pair examples split a **public** program. This exercises
the compiler and its wiring prices. Only the cascade
depends on private attribute tables.

* **Inference.** Seven subjects, four attributes. Seed
  0,1. At step i from 2 through 6 give attribute 2 on the
  first i+1 subjects to owner A, and attribute 3 on the
  same subjects to owner B. Give both attributes on 0,1
  to both owners. Thus the first i+1 have both after
  pooling, but either owner alone should gain nobody.
  A knows attribute 0 on everyone except i−1,i.
  At i=2, B knows attribute 1 except on 0,2. At later
  steps B knows it except on 2 through i. Try adding
  the single fact (1,0) at the first step in A's data.
  Expect a common new condition which blocks subject
  2. This should break the entire chain.
* **Twelve pairs.** The 50-tap construction with every
  even endpoint present. Also run it with endpoint 23
  included. Expect only the latter run to set the flag,
  on its twelfth and last step.
* **Ring.** [Twelve positions](collective-rotation.md)
  and seed 3,8,11. Use one and three auxiliary bits in
  separate sessions. In both cases position 11 should
  set 0 but the new 0 must not be passed to 1.
* Begin with a single position test of loading, activity,
  replies and clearing. Use this same size for timing
  counterexamples.

For each tap both guard directions share one resolved
permission. Read all states on one RX per state per
owner. Read all group outcomes once. Use padding ports
only if necessary. Audit driver disjointness on every
net. Use the original two million source chip edges.
Record any extra probes separately.

### Results and replay choice

[Compiler](../../scripts/collective/contexts.py),
[pin programs](../../scripts/collective/context_pins.py),
[tests](../../test/test_collective_contexts.py).
The simultaneous source model reproduced all predictions
below after one adjustment. The first probe disagreed
at chip 4, tick 372. The timed clamp's boundary already
drives low. L=6,H=1 released one tick too late. Use L=5,H=2
so that the six actual lows starting at E+2, E=352+8N,
are followed by release at E+8 and E+9. A detector with
stride four can only take the first of these highs.
After c data matches the last hit is E+8(N+1−c)
and BUSY falls four clocks later.

Every TX outputs a grant on pin zero. On the state clocks
two drivers with low durations one and three mask opposite
ends of a word. A third duration, five, masks the early
part of the group cycle. Each can clock two lines. Use
the duration-five RX for state at t+1, the duration-one
RX for group at t−3, which is the preceding window's
group observation at t+5. The first such reading is a
masked low. Thus the blank exports the final group as
well as the final state. The two opposite tests on any
incidence use the same resolved permission throughout.

| Two-owner case | Steps | Chips | Nets | Raw TX bits | Packets | Final state sample |
|---|---:|---:|---:|---:|---:|---:|
| Inference, each | 5 | 116 | 39 | 336 | 748 | 1,129 |
| Trigger, each | 12 | 217 | 101 | 1,300 | 1,385 | 1,185 |
| Ring, 1 extra | 13 | 113 | 52 | 728 | 721 | 1,193 |
| Ring, 3 extra | 5 | 130 | 60 | 360 | 830 | 1,129 |

All four costs include the 736-clock boot, with zero-based
sample times. All programs in this short panel cost 1,983
clocks through release. Independent scripts for every chip
are run in parallel. Shorter sweeps did move the sample
earlier but did not shorten the fixed host transaction path.

* The two private tables in the inference example each
  leave the seed alone in the equation model. Pooled,
  they gave `1100000`, `1110000`, `1111000`, `1111100`,
  `1111110`, `1111111` on both owners' RX. With the one
  additional fact, the histories remained at `1100000`.
  This is monotone in the selected set **for a fixed
  context**. Supplying additional attributes can also
  impose a stronger common requirement.
* The extra endpoint set z only on the twelfth step.
  Both ring layouts correctly returned `100110001101`
  on the visible positions. Neither allowed the second hop.
* One tick of state delay changed a selected singleton
  to absent. A return lag of one worked in the empty case,
  two made the empty singleton appear selected. One clock
  of follower grant lag preserved `10` in a two-state
  example, two changed it to `11`. These are sample
  digital failures, not a general lag theorem.

Take all 12 successful and controlled sessions to RTL and
guard-03 functional gates. Use suites `context_boot`,
`context_controls`, `closures`, `disjunctions` and
`one_hop`. Budget two million chip edges per model
and predict 1,901,697. Use one experiment and at most
four simulator processes. Compare source hashes and
all suite bytes across the two digital implementations.
No physical or candidate changes.

### Digital replay

All twelve passed in [context-01](journal.md#closure-replay-december-30).
The 1,901,697 chip edges per model include 85,269
on the five controls and 460,056 on the two private
inference cases. The RTL and gate suite files were
byte-identical. Each case agreed with the prior source
reference and with every source-only report field
apart from replay metadata. This confirms the selected
digital observations, including the predicted errors.
It gives no board-level skew or service margin.
