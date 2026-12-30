# Programming the scheduling guard

[The scheduling experiment](collective-booking.md#inverse-problem)
asks the inverse question. Specify an outcome for every starting
stage and find a shortest sequence of dates that computes it.
Keep all k = 2m−1 stages of progress, including counts of full
turns. Use the study's budgets for synthesis and proof.

## What is a program?

A date is m approval bits. At even stage 2i its bit i decides
whether to advance. At odd stages advance unconditionally.
Consequently every block acts by a nondecreasing F on the integers,
with F(j+k) = F(j)+k and F(j) ≥ j. Knowing just the k values starting
at zero suffices. If A and B are consecutive blocks, the combined
answer at j is B(A(j)). This is also the composition of their optimal
schedules, as proved in [Booking](../../Pinwheel/Collective/Booking.lean).
A proof for the engine appears in the
[clock theorem](collective-booking.md#clock-theorem).

There is existing algebra here. Conjugating by sign, f(i) = −F(−i),
puts these functions in the extended affine nondecreasing parking
functions in [Denton, Definition 4.5.2](https://arxiv.org/pdf/1108.4379#page=92).
The alphabet matters. We ask which of these maps can be made by
**parallel decisions on the even stages with forced movement on
the odd stages**, and at what exact times. Positive shifts are
essential. Even a map in this larger family can be impossible
at every length. For example, at k=3 the entries 1,1,4 include
a fixed odd stage. Positive length is impossible as the first
date would move that stage. With one turn added, 4,4,7 takes
five dates.

## Exact interval

Here is the criterion implemented by
[the compiler](../../scripts/collective/booking_maps.py). Write
C(h,j) for the number of strict increases in F from h up to j.
There are j−h such steps in total. Let W(x) count waiting
positions strictly before x, with W(0)=0. Extend to negative
arguments using W(x+k)=W(x)+m. Waiting positions are even
residues modulo k.

1. Length n must be at least max(F(j)−j).
2. For **every** h ≤ j, if W(F(j)+1)−W(h) ≤ C(h,j), length n
   must be at most F(j)−h−C(h,j).

These conditions are necessary and sufficient. The
two inequalities give a whole interval of lengths, possibly
empty. If F is feasible at all it is feasible at its greatest
displacement. Upper bounds concern preserving the exact total
progress. Extra full turns count.

To compute the upper bound it suffices to consider k choices of j
and k choices of h between j−k+1 and j. For each such pair also
consider every translation of h back by whole periods. The excess
of waiting positions over strict increases changes by m−R and
the upper bound itself changes by k−R per translation. Here R is
the number of strict increases per period, equivalently the number
of distinct output stages. Use a ceiling division to reach the
first applicable bound if there is one. This gives O(k²) integer
operations for the interval, even at very large progress values.

### Why these constraints?

Follow all starting positions at once. Think of j as a particle
that must end at F(j). Every time step can add at most one.
Particles ending at different positions can never meet. Hence
at every time the distance from particle h to particle j must
be at least C(h,j).

Consider a point z at or to the right of h. Suppose

```text
z ≤ h + C(h,j) + t
W(z) − W(h) ≤ C(h,j).
```

Then particle j must have reached at least z at time t. To see
why, charge the steps from h to z to either dates or required
separations. A step from a possible waiting position must use a
separation. Every other step can use a date, since any particle
that actually sits there has to advance. The inequalities supply
enough steps of each kind. Follow this argument in increasing
position order. Use the next strict edge of F to move to a later
particle whenever paying with separation. Its current position
is at least one greater. Use the next date otherwise. Unspent
separations and dates cannot decrease the answer. Setting z to
F(j)+1 gives constraint 2.

### Constructing all intermediate states

Let B(j,t) be the greatest z so forced by any h ≤ j. Initially it
is j. From one date to the next it cannot decrease or increase by
more than one, and must move at a forced position. It has at least
the required separations. Compute the next row by first advancing
the forced positions, then enforcing the separations from left to
right, including the seam. Two passes suffice as there are at most
k required increments around one turn. The recurrence takes the
maximum of the contributions from those k positions.

Take actual positions at time t to be

```text
A(j,t) = max(B(j,t), F(j) − n + t).
```

The second term prevents running out of time. Conditions 1 and 2
give the endpoints. Neighboring trajectories that meet must have
equal destinations and remain together. In particular, if B forces
the right neighbor to move, its witness either also applies to the
left, or starts at the right neighbor and requires that the current
position cannot wait. In the latter case the left must also move.
Thus one bit can implement the decision of all particles sharing
a stage. The compiler reconstructs the actual common decisions,
checking the next row and the final target. After the interval
check it uses O(k) operations per date with O(k) working space.

## Tests and counterexample

Use `PYTHONPATH=scripts python3.12 -B -m collective.booking_search`
and `python3.12 -B -m unittest test.test_collective_booking`.
Normalize by requiring 0 ≤ F(0) < k. This leaves
k binomial(2k−1,k−1) possibilities by choosing F(0) and a weakly
increasing tail of length k−1 from the next k+1 values including
F(0). Keep the jump back to the first position. A constant
residue map can have k different places for a turn.

| k | Normalized maps | Need one additional turn | Longest shortest program up to turns | Direct breadth-first depth |
| ---: | ---: | ---: | ---: | ---: |
| 3 | 30 | 10 | 5 | 20 |
| 5 | 630 | 224 | 9 | 20 |
| 7 | 12,012 | 4,013 | 13 | 13 |
| 9 | 218,790 | 68,092 | 17 | — |

The breadth-first check enumerates every parallel letter and
compares the exact set of **unreduced** maps at every length to
the compiler. At length 13 and seven stages there were 15,768.
The larger survey uses forced-motion bounds at both endpoints
of each interval, including empty intervals. It also tests a
full turn added to each normalized representative. This second
check relies on the recurrence and does not search all words.

For k=9, R=6 and F=(2,2,4,5,6,7,8,8,8) the lengths are [2,2],
[11,23] after adding nine to every entry, then [20,47]. The
eventual increase in the upper endpoint is 24. The first increase
is only 21. At k=9 exactly five realizable normalized targets
showed such a transient, all with rank 6. This motivates a proof
with an explicit hypothesis about displacement.

## Generalization and new questions

At `ffdbe1ed` keep the order and unit speed limit. Replace the
even phases with **any periodic subset** of positions at which
waiting is allowed. Use integer-valued cumulative counts for the
strict changes C and permitted waits W. Aim for a necessary and
sufficient interval theorem, including constructive existence of a
single common decision at merged positions. Recover the actual
booking dates by specializing the waiting positions. Separate
the mathematical alphabet from the timed hardware realization.
For the latter any subset of the even positions can be selected
by leaving some checkpoint approvals permanently open.

Seek an exact scaling law after the transient, and prove an
explicit threshold where possible. For k=2m−1 conjecture that
any lift of largest displacement ≥ k is attainable in exactly
that many dates. Then every normalized lift needs at most one
additional turn. Test a uniform duration that is optimal for
implementing *all* maps under the appropriate quotient. Keep
the same proof and search resource limits.

One fixed number of dates without adjustments cannot give
all rotations. Try a single offset d shared by the guard starts
and known to the decoder. Compile G(j) = F(j−d) plus a fixed
number of full turns, so G has displacement exactly k. Read
input j by starting at j+d with the wrap accounted for. If the
threshold conjecture holds this is a k-date universal program.
Check sharpness using F=(1,1,k+1,…,k+1). Also try output rotation
and state explicitly what information the decoder is allowed.

### How much is a wait position worth?

The proof of necessity suggests a stronger question. Hold the
speed, cycle of k ≥ 2 positions and target family fixed. Vary the
positions where waiting is an option, from one to all k. If D(d)
is the greatest distance between a waiting position and its d-th
successor among waiting positions on the integer line, test

```text
T = k + max { D(d) − 2d | 1 ≤ d < k }.
```

Conjecture that **every** target with largest displacement N is
possible in exactly N dates iff N ≥ T, where the quantifier runs
over all ordered lifts of degree one, with no sign restriction.
Also test if T is the smallest uniform number of dates up to an
input translation. This gives one way to compare opportunities
to wait, without pricing an unimplemented hardware change as free.
Use the same Lean budget and direct word searches on small periods.
Vary k and the subset. Keep word sets below two million live maps
per partition. Track extreme intervals, a witnessing obstruction
and placements that attain the best possible bound for a given
number of choices. For two-sided translations, look for a
separate sharp bound. A compiler may supply fixed translations
along with the word. They must work for all inputs.

## Proof of the exact interval

[Model and necessity](../../Pinwheel/Collective/Synthesis.lean)
use arbitrary nondecreasing integer period lifts, with C and W
supplied by their first differences and periodicity laws.
[Motion](../../Pinwheel/Collective/SynthesisMotion.lean) proves
that B exists and obeys the finite recurrence. In particular
`Model.lower` gives all predecessor bounds and `Model.witness`
attains the maximum within one period. The separation contributed
per turn is at most k. Hence replacing a distant predecessor by
one a turn closer never makes the bound weaker.

[Word](../../Pinwheel/Collective/SynthesisWord.lean) proves
`Model.agree` at merges, constructs the periodic decision for
each date, and proves `exactLength` and `shorten`. Given the
two inequalities, the latter lets us use any length down to
maximum displacement. The proof uses classical choice of a
greatest forced position. The Python compiler instead uses
the recurrence with a cyclic scan. It advances from occupied
positions exactly as prescribed. Unused positions may differ
without changing the result. The proof establishes the
recurrence and existence of a word. It does not verify the
Python implementation or its operation count.
