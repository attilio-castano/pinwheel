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
