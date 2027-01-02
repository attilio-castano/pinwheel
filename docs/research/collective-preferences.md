# Choosing a certificate with a credit

Start from the [two returns](collective-hall.md) at `763b3064`.
Instead of always asking for both extremes, give each job
one private preference bit. Let each choose **one** of the
two local rank values c and c+1 on a common return path.
Keep every actual award unchanged. No host sees the other
preferences. No host adapts its commands during the run.

## Mathematical targets

1. Does every preference word give a tight set? Can every
   tight set be produced? Test a stronger claim. The map
   is a monotone retraction and the result is the unique
   tight word lexicographically closest to the input when
   reading from the last job to the first. Compare with
   least disagreement by count. Seek an unbounded gap.
   Try the proof for arbitrary Γ-free masks.
2. How expressive is the family of valid sets? A full
   matching suggests an implication from each requester
   to the owner of every window it accepts. What if
   there is slack, more than one award, or a short job?
   Find the exact free choices after removing forced
   rows and identifying rows with identical membership.
3. For positive quantities in deadline order, conjecture
   that the answer families up to isomorphism are precisely
   the ideal lattices of posets whose principal ideals are
   consecutive in some common order. Compare [Paul and
   Ghosh, §2, Theorem 2.2](https://pdfs.semanticscholar.org/f0be/dc08cd7c6d3284859f7716a1309c79c5421c.pdf#page=3)
   on interval catch digraphs. Are there small obstructing
   posets? What changes with non-interval masks or a second
   communication phase?
4. A balanced market could itself be a logic program. Take
   one unit per row, every slot usable, every schedule
   perfect. Compare a row's result with AND and OR of
   preference bits, including nested formulas. Can we make
   a nontrivial decision without changing the allocation,
   the optimum or any TX or RX data? Compare with
   [programming the holds directly](collective-timed-formulas.md).

## Experiments

Validate against independently listed subsets on small
markets. Try all labelled posets through order 5 or 6 by
enumerating topological orders or symmetry representatives.
Check ideal closure and projection on all small inputs.
Up to two million live states per partition. Pulse-level
evaluations limited to 100,000. Use the same one-search
rule and single-threaded development proofs as before.
Allow up to four million source edges for a new experiment
including pilots, under fresh names in `build/collective/`.
Prefer two-word images, fixed links and deadlines and
local changes to a single START count. Charge ports,
commands, clocks, public timing and all auxiliary masks.
Decide on any RTL and functional cell replay separately
after the source results. Keep the guard-03 release and
candidate files fixed. No physical or external actions.

## A projection onto all optimal certificates

For Γ-free requests use the actual awards, starting at the
last row. Maintain the union of wishes of the selected
suffix. A zero preference chooses inclusion only when
forced. A one preference chooses inclusion whenever legal.
The [two tests](collective-hall.md#proof-and-construction)
are exactly what we need. A short row or a row with an
award in the union must belong. A row may belong iff *all*
of its unclaimed opportunities are in the union.

Every eligible suffix extends, because the forced condition
implies the allowed one. If a preference conflicts with the
answer, no tight set with that **same suffix** could honor
it. The result therefore agrees with the preference word
at the last position where it differs from any other
feasible choice. It is uniquely closest in the order that
gives the last job first say, then the previous job and so on.

Three useful consequences follow.

1. Every tight set is available. Supply its membership bits
   and get them back. Running the projection twice always
   gives the result of the first run.
2. Changing any preference from 0 to 1 can only add members.
   Both tests are monotone in the suffix union. This gives a
   monotone retraction, with the two old extremes as its
   values on the all-zero and all-one words.
3. This does **not** minimize the number of disagreements.
   Give d unit jobs the same d open windows. Only the empty
   set and all d jobs are tight. A final one after d−1 zeros
   selects all jobs, with d−1 disagreements against just
   one for the other feasible choice. The ratio is unbounded.

In the interval case, each row simply chooses whether to
time opportunity c or c+1. The rest of that row's return
circuit is independent of the bit. In particular, all the
awards are independent of these choices.

See [existence](../../Pinwheel/Collective/HallGuide.lean),
[priority](../../Pinwheel/Collective/HallPriority.lean),
[monotonicity and image](../../Pinwheel/Collective/HallRetraction.lean)
and [Series.priority](../../Pinwheel/Collective/HallSeries.lean).
The latter is about compositions of dates under the rank
and hold laws. It does not take receipt of a host command
or a physical propagation time as an axiom.

## A return stage from actual guards

A convenient way to see the two uses of a counter is to
read a copy guard at two phases. Six ticks after the beat,
its high level passes a hit on to another counter. At the
beat itself the output stays low until the whole count
finishes. The two observations have [distinct proofs](../../Pinwheel/Collective/MirrorSample.lean).
The circuit uses different counters for the supply and
the chosen rank, since the counts and inputs differ.

1. A [local rank bank](../../Pinwheel/Collective/MirrorRanks.lean)
   can be as small as one counter at c or c+1. Compare
   BUSY fall times for ranks 1 through c with N if a full
   list of awards is wanted. The local c counter can serve
   both purposes. The bank listens in parallel with the
   forward booking circuit.
2. If the chosen rank occurs at j, the counter has finished
   by the following beat. Give its signal a second veto
   starting at N+1 and use the **inverted** first-input
   test for a timer with k+1 credits (k ≥ N). It counts
   min(j,N)+1 beats up front, then enough forced hits to
   finish at k+(N−j), with truncated subtraction. Read
   on the grid whose origin R is k+1 periods from the
   original start. [The first high date is N−j](../../Pinwheel/Collective/MirrorTimer.lean),
   even for a rank in the dummy tail.
3. This high signal and one more [timed veto](../../Pinwheel/Collective/MirrorMask.lean)
   drive a counter that blocks just [N−j,N−release)
   among return dates 0 to N. It spends its remaining
   credits after N. Half a period after R, a final guard
   [waits for both](../../Pinwheel/Collective/MirrorHold.lean)
   the incoming date s and the absence of this block.
   It computes hold(N−j,N−release,s). Twelve clocks later
   its own signal has exactly the form required by the
   adjacent stage.

These statements use the Ready transition semantics with
explicit launch and final-command conditions, clock and data
apertures, raw pin contacts and zero or one tick per tap.
They don't infer a physical margin from a nominal clock rate.

## Composing a whole panel

[Wired.decide](../../Pinwheel/Collective/MirrorDecision.lean)
is a conditional refinement from contacts to the decisions
above. Give each of D rows positive quantity, with total C,
and let N > 0. At least

    max(2N + C + D, 3N + 2D + 1)

periods of 12 clocks suffice in this contract. These are
sufficient lengths, with no assertion of necessity. The
concrete programs reserve one more in the second term.
Each counter must still fit its START field. No restriction
on D or the shape of the gaps is used as a proof by cases.

* A [row](../../Pinwheel/Collective/MirrorRow.lean)
  consumes one period of the remaining train. Its data
  invariant carries arbitrary real availability followed by
  a gap of precisely the shortage so far, then all highs.
  A [monitor](../../Pinwheel/Collective/MirrorFinish.lean)
  looks for the first high starting at the dummy boundary.
* For a row with d remaining rows to its right, k = N+2d.
  Its [return counter](../../Pinwheel/Collective/MirrorBack.lean)
  starts exactly one full period after its right neighbor's,
  because the forward origin is earlier by one period.
  The final row sees an always-high return input. The
  [common strobes and masks](../../Pinwheel/Collective/MirrorSchedule.lean)
  give the required beats and private interest tests.
* [Induction](../../Pinwheel/Collective/MirrorCompose.lean)
  gives the measured dates, the chosen series and, with the
  full rank bank, the allocation. With ordered deadlines the
  decoded word is a priority-optimal tight certificate, and
  the loss counter measures the exact deficiency. Two
  instantiations with uniform opposite preferences give all
  one-unit predictions via Decision.upper and Decision.lower.
  The slot queries additionally need the union of the
  windows in the selected word.

[Wired](../../Pinwheel/Collective/MirrorPanel.lean) specifies
the required taps, command conditions and sample contracts.
It allows multiple taps to differ in lag. It does not
construct a placement, check electrical feasibility or
derive that every compiled host packet sequence meets its
hypotheses. Concrete simultaneous runs test that gap at
particular counts. The two simultaneous extremes can use
the same forward signals. The theorem describes one return
at a time, so it can be instantiated on each separately.
