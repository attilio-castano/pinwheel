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

## A proposed return path

The tight-subset proof suggests a second computation in the
opposite direction. Try it **within the same run** without
any host intervention. For this experiment take strictly
positive demands. An interval [r,d) may be empty. Deadlines
are nondecreasing. Index slots and stages from zero.

Working backward, include a stage if it is short or one of
its awards lies in the union of the later selected sets.
At any real award of this stage every later deadline is
strictly greater. Thus the only needed state is the **minimum
release** among later selected sets, with N for none. Reverse
the order by representing release y as elapsed slots N−y.
Write w = N−r. Let h = N−j for a full requester whose final
award is j, and h = 0 for a short one. Conjectured update,

    include iff s ≥ h
    output w on [h,w), otherwise s
    include iff output ≥ w

This is one monotone extensive transformation, dual to a
[Catalan map](collective-catalan.md). Try to compose these
in time, with output alone giving local membership by a
fixed public deadline depending on r. Try to avoid even
sending h to a local processor.

### How to reverse a time

* Duplicate the inputs of claim on an opening guard G with
  c credits. It releases permanently when full. Sample it
  **at A**, after the ordinary release transients have gone.
* Let a timer with K = N+1+padding credits count A ticks
  when G is still active. Include the first dummy slot.
  Force the input low from N+1 for K periods. Try to have
  the timer ready after exactly h reverse slots, with the
  reverse origin at K.
* Reverse origins for stage i should be D−1−i periods
  later than for the last stage. The forward origins moved
  the opposite way. Try padding = 2(D−1−i). Use a veto at
  A when the timer has finished and the reverse slot is
  less than w. Hold this gate off from w through N, then
  let its N+1 credits drain.
* A one-credit opening guard at B should see the previous
  return and this veto. Its **permanent** release supplies
  the next, earlier, stage. Try to propagate exactly one
  period per stage plus the delays required by the updates.
* Allow up to max(2N+sum(c)+D, 3N+2D+2) A and B periods
  including clearance. Check the boundary cases, program
  ends and independent one-tick delays. Count all extra
  guards, masks, timing and traffic. Keep the original
  source and replay budgets for the combined experiment.

Two deliverables would be especially useful. First, test
whether the local threshold of a single return edge identifies
each member of a subset whose demand and actual union size
certify the measured deficiency. Second, test whether the
awards can also be issued directly, or read out as BUSY
times at a stated extra cost. Avoid using internal simulator
events as public outputs.

### A stronger target

There may be two useful return paths. Run the proposed one
at the **last award** and another at the **first unserved
opportunity**, using the same forward computation. Test the
hypothesis that these produce the least and greatest tight
subsets under inclusion. For any single proposed one-unit
change in a requester's quantity, with everything else held
fixed, this would give the new optimal shortage and the new
optimal number of awards. Test all such alternatives against
fresh solves, including changes to requests which the
current allocation fully serves. Check whether the same
idea yields a sensitivity result for the available windows.
Include both directions in the original experiment budget.
