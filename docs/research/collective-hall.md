# Reading the unavoidable shortage as elapsed time

Opened at `bbe2553d` after [allocation](collective-allocation.md).
What if the **first** post-horizon opening, instead of the
last, carries a min-max theorem?

## Hypothesis

For a priority-ordered binary table of requesters by slots,
look for this forbidden submatrix (indices need not be adjacent).

    1 1
    1 0

This is the [Γ-free condition](https://www.cs.kent.edu/~dragan/JofAlg-article.pdf#page=13)
in the given orders. Intervals ordered by increasing right
endpoint are one application. With unit demands compare
[Glover's rule for convex matching](https://cs.au.dk/~gerth/papers/mfcs07matching.pdf#page=2).
A demand c here is for c **distinct** unit windows. They
need not be consecutive. Slots may be unavailable because
of any number of independent vetoes.

Try to prove that the stable allocation is maximum in size
for every choice of these capacities and every availability
mask exactly under that condition. Prove that the sum of
missed units equals the largest excess of the combined
demand of any subset of requesters over their union of
usable slots. This is Hall deficiency. The general matching
duality is classical, see also [Goemans on matching and vertex
covers](https://math.mit.edu/~goemans/18453S17/matching-notes.pdf#page=2).
Seek a constructive tight subset using the actual allocation.
Apply the argument at every cut and see what can be said
about relative priorities and monetary or scheduling weights.

## Device question

Use the dummy slots from the allocation engine. Try one more
listening guard for the very first forwarded event after N.
Does the delay in slots give the maximum deficiency, even
on dense and overlapping constraints? Seek examples with
more than one overloaded region. Distinguish the total from
the worst *single* region. Include a violating table on
which the delay exceeds the optimum.

Try **no TX or RX payload** for interval inputs. Encode
a veto interval by the start time and duration of an
unguarded word. Try to return individual assignments as
times too. No host may adjust a command to data it learns
during the run. Charge the timing of the commands themselves,
timebase, releases, command traffic, devices and clocks.
Compare with an ordinary compressed interval message and
an offline scheduling algorithm. Test whether the program
simultaneously produces information a host can check with
less work than reconstructing the whole history.

## Resources

Use the existing digital timing and one-tick lag model. One
search or simulation at a time, four vvp workers at most,
single-threaded proof development. Limit searches to two
million live cases per partition, at most 100,000 small
pulse simulations and five million source edges including
failed attempts. Decide on RTL and functional cells after
the first runs. Use fresh names under `build/collective/`
and preserve failures. No guard-03 changes, physical
qualification or external operations.
