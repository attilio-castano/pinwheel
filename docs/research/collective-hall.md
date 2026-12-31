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

## Which change would help?

The first result is for **arbitrary** Γ-free interests.
Let L be the intersection and U the union of all sets of
requesters with maximum deficiency. Both are themselves
tight. Let W(S) denote the union of *all* the windows they
want, even windows currently closed. For each alternative
separately, get the following predictions from **one**
schedule and its L and U.

| One change | Optimal shortage | Otherwise |
|---|---|---|
| Reduce i's positive quantity by 1 | Falls by 1 iff i ∈ L | Unchanged |
| Raise i's quantity by 1 | Rises by 1 iff i ∈ U | Unchanged |
| Open one closed window j | Falls by 1 iff j ∈ W(L) | Unchanged |
| Close one open window j | Rises by 1 iff j ∈ W(U) | Unchanged |

Subtract the predicted shortage from the **new** total
request for the optimum service. Someone with every request
served can still be in L. Reducing their request by one then
admits another unit of someone else's demand. A window can
be idle or interchangeable without changing the total.
These are marginal answers. They do not promise a schedule
for an alternative, or add up for simultaneous changes.

### Proof and construction

The general minimum-cut lattice has a long history. See
[Finding Diverse Minimum s-t Cuts, Lemma 3.11](https://arxiv.org/pdf/2303.07290#page=10)
for the Picard–Queyranne representation. One could use a
capacitated flow network here, with large capacities on
the compatibility edges. What matters for this experiment
is finding the two extremes with **local** operations that
fit the chronology of the existing allocation.

* `HallMarket`, `HallBound`, `HallLift`, `HallOptimum`
  prove the weak bound against arbitrary feasible awards,
  attain it in Γ-free order, and prove optimality. The
  lift works because the residual unclaimed opportunities
  are later than every award. Any selected later requester
  wanting an award must also want those later opportunities.
  `HallInterval` specializes to deadlines and connects to
  the previous duplex chain via `Checked.maximum`.
* Work backward with a tight suffix on the supply remaining
  after this row. To **skip** the row and preserve tightness
  it must be full, and the suffix union must contain none
  of its awards. To **add** the row and preserve tightness
  that union must cover every unclaimed opportunity of the
  row. These are equivalences, including necessity of a tight
  suffix. See `HallSlack.lean`, theorems `avoid` and `select`.
* Both choices can be legal. `HallMark` and `HallExtremes`
  prove that adding only when forced yields L and adding
  whenever legal yields U. Each decision is monotone in the
  suffix union. Keep the actual membership bits, since two
  different selections need not have different unions.
* For every subset a one-unit perturbation changes its
  excess by zero or one in the relevant direction. Integral
  slack makes it sufficient to inspect the extremes.
  `HallChange`, `HallSensitivity` and `HallSupply` prove all
  four rows of the table. Their arithmetic is unbounded. Applying a change
  on hardware would require a fresh resource check.

This proof is at the assignment level. It does not yet say
that a return wire carries these sets.

### A cost question from the reverse calculation

For fixed N, let X be the real supply **at a cut** (the
unused supply after a prefix). Assume this supply is common
side information at that cut. The suffix gets X, not the
private prefix. How many distinguishable messages are needed
from the suffix for the prefix to know **all its own** L
and U membership bits? Charge one deterministic message, all
positive capacities, public N, and all choices of prefix and
suffix in deadline order. Allow arbitrary initial supply and
a common suffix depth fixed in advance for lower bounds.
This formulation does not give the decoder the suffix's
outgoing stream, shortage or schedule.

For X a binary word, let a be its number of zeros, b the
number of occurrences of 01, and Z and Y their slot sets
(the right index in 01). Test the following conjectures.

* Only the comparisons of the L frontier at Z and the U
  frontier at Y matter. Can a local induction propagate
  this equivalence back through any prefix? Check especially
  first openings at index 0 and past an unmarked row.
* With frontiers in release order rU ≤ rL, count the
  different pairs of signatures. For a fixed X try to get
  exactly 1+b plus the sum over z ∈ Z of
  (1 + number of y ∈ Y strictly before z). Try to attain
  **every** signature by two jobs at deadline N with a
  fixed positive-demand range and no change in total
  demand. Try distinguishing any two by one prefix job.
* Vary X. Check b ≤ floor(N/2) and whether packing 01 as
  early as possible gives the worst-case count
  (N−b+1)(b+1) − b(b+1)/2. Compare the required alphabets
  with two actual times on N+1 dates. Count bits and time
  separately.

Use Lean for structural arguments. Independently enumerate
small markets and all short words, counting only real slots,
under the same source and search budgets. The bounds would
apply to this interface. They leave open the cost of the
forward pass and of providing the common information.

## Exactly what crosses the cut

The proposed signatures are exact for the interface above.
A useful middle ground emerges. The stages can use two dates,
with one date on each of two wires. A single date on the same
scale provably cannot do their joint job in the worst case
for N ≥ 3.

### Two threshold probes suffice

In decreasing time order, the state of a suffix is a pair
0 ≤ sL ≤ sU ≤ N. In release order write rL = N−sL and
rU = N−sU. The order follows by L ⊆ U and taking minimum
releases with N as default.

* To mark L, compare the last award against rL. A missing
  award selects unconditionally. Every actual last award is
  a zero of X.
* To mark U, compare the **first unserved opportunity**
  against rU. Its absence selects unconditionally. A real
  denial j is open in X. Since demand is positive and this
  is an interval, its preceding slot has either already
  been taken or was unavailable. Thus j is a 01 in X. An
  opening at index 0 has no predecessor and cannot count.
* On selection, lower the corresponding release to the minimum
  of the old release and this job's start. Otherwise keep it.
  Reading the new release against the local start gives the
  same bit. This is the hold rule in reversed coordinates.
  The rule can be applied without knowing the other date.

Why do longer prefixes reveal nothing more? A zero before the
job remains a zero after it. A 01 before the job either remains
a 01 after it or the job used its right position j. In this
last case the updated U comparison at j is just the job's
U membership. If selected the new frontier covers j. If
skipped the first unserved opportunity is later than j and
even that opportunity lies before rU. Thus the restricted
comparisons propagate through an arbitrary prefix.

Conversely a common earlier job can expose any differing
comparison. For L, add one available window at the chosen
zero and request that one. For U, add availability at the
zero of the chosen 01 and request one unit starting there.
The first denial is precisely the one. Both experiments leave
**exactly X** for the suffix. The job can stop at the end of
the test or have deadline N.

### Count and realize every message

Write Z for the zeros and Y for the right positions of
01, b = |Y|. A signature is a pair of suffixes of Z and
Y. Choose z as the first selected zero, or N if none. We
can take rL = z by moving the frontier to the right until
it meets that zero. This preserves the first suffix and
makes **every** feasible second suffix possible. It must
include all y ≥ z, and may start at any y < z. This gives

    messages(X) = (1+b) + Σ_{z ∈ Z} (1 + |{y ∈ Y : y < z}|).

Here is a two-job realization of every signature, at
deadline N. H is the number of ones in X. Assume H < N.
Let v be the first selected member of Y, or N if none.
Give the first job release z. If v < z, give the second
job release v and exactly as many units as there are ones
in [v,z). Otherwise give it release N and one unit. Give
the first job the rest of the fixed total H+2. Each
quantity is in [1,N]. The first job is always short and
uses every opportunity from z onward. The second either
contributes nothing earlier or is exactly full with no
remaining opportunity. In the latter case it joins U
alone and advances rU to v. The empty second window in
the former case is short, changing neither effective
frontier. When H = N there is only one signature.

For fixed b each reopening uses a distinct preceding zero.
The k-th reopening can precede at most |Z|−k zeros, counting
k from one. The sum is maximized by the word (01)ᵇ followed
by zeros. Since |Z| ≤ N−b this gives precisely

    (N−b+1)(b+1) − b(b+1)/2.

The forward difference in b is N−2−3b. Take b = ⌊(N+1)/3⌋,
which fits even for N = 1, 2. Substituting by residue modulo
3 gives the worst-case alphabet ⌊(2N+5)²/24⌋.

| N | Worst alphabet | Fixed bits | Dates on one wire | Ordered pairs of dates |
|---:|---:|---:|---:|---:|
| 3 | 5 | 3 | 4 | 10 |
| 8 | 18 | 5 | 9 | 45 |
| 32 | 198 | 8 | 33 | 561 |
| 512 | 44,118 | 16 | 513 | 131,841 |

This is a bound on symbols for **one deterministic return
message**, with X known on both sides and assignments already
done. It applies even if both sides know the total suffix
request and depth. It does not price additional observations,
interactive replies or different time resolution. At N = 512 coding all ordered pairs uses
18 bits. Two independent date fields use 20 bits. Both
figures describe binary descriptions of the times. The
circuit spends clocks to represent them.

### Evidence

The two threshold laws are proved in `HallFrontier` and
`HallReturn`. See `Return.decode`. The observable positions,
propagation, composition with the suffix and the two converse
probes are proved in `HallVisible`, `HallInterface` and
`HallProbe`. In particular `exactTests` concerns the abstraction
with an arbitrary frontier supplied at the cut. The two-job
realization, counting and maximization above are pencil proofs.
The [enumeration](../../scripts/collective/hall_search.py)
uses [independent matching and subset calculations](../../scripts/collective/hall.py)
and an [executable construction](../../scripts/collective/hall_cost.py).

* Every three-by-three interest table, supply and demand from
  0 to 3, 262,144 solves. Exactly 330 of 512 tables passed
  universally. Checked all 1,393,920 valid unit changes for
  the 330 against fresh augmenting-path solves. At four slots
  with 0 or 1 demand, 1,888 of 4,096 tables passed universally
  in 524,288 solves. Both sets are exactly the Γ-free tables.
  Necessity for all sizes follows by keeping just the two
  columns in a forbidden pattern and giving just those two
  requesters unit demand. Greedy serves one, swapping serves
  two. This argument uses permission to set other demands
  to zero.
* 75,600 three-job schedules on three windows with deadlines
  in order. Checked both certificates independently.
* 1,549,938 one-row transitions through N = 7 on all ordered
  date pairs. Checked that equal input signatures give equal
  answers and equal outgoing signatures.
* Counted and realized 274,431 signatures over all words of
  lengths 1 to 13. Distinguished all 135,488 pairs of
  different signatures for the same X through length 10 by
  recomputing both complete schedules with the probe in place.

Run `PYTHONPATH=scripts python3.12 -B -m collective.hall_search`.
