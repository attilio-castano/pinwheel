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

## What can a fixed program length buy?

Keep the cycle, the speed and order. The target family is all
nondecreasing integer maps F with F(j+k) = F(j)+k. Allow negative
outputs in the specification. Every actual program still moves
only forward. For the booking guard with k = 2m−1 and m ≥ 2 we
get **sharp worst cases**.

| Public adjustment, fixed for the whole map | Dates | Guarantee |
| --- | ---: | --- |
| Whole turns at the output | ≤ 2k−1 | Variable length. Every normalized target needs at most one extra turn. |
| Translate the start | k | One fixed length for the entire family. |
| Translate the start and the result | k−1 | One fixed length for the entire family. |

Specify offsets s,e. The program computes G(x) = F(x+s)+e.
To read F(j), divide j−s by k to get a signed quotient z and
remainder i. Launch the guard at i. The answer is G(i)+zk−e.
For a start adjustment alone set e=0. For whole output turns
set s=0 and require e divisible by k. The offsets are public
program data. No table indexed by the input is given to the
decoder. A fixed length with only whole turns is impossible.
To realize a rotation all k stages must stay distinct. Every
date must then advance all of them because at least one is
forced. The length determines the rotation.

In particular any F with maximum displacement N ≥ k takes
exactly N dates at its shortest. A normalized F has
0 ≤ N ≤ 2k−2. If F is impossible, N < k, and F+k takes N+k
dates. A negative turn would make F(0) negative. The example
(1,1,k+1,…,k+1) has N=k−1 and fixes the forced position 1,
so it needs 2k−1 dates up to turns. See
[Turns](../../Pinwheel/Collective/SynthesisTurns.lean).

These are properties of the scheduling alphabet. The
[Booking bridge](../../Pinwheel/Collective/SynthesisBooking.lean)
proves the equivalence to actual lists of Boolean days on all
starting phases, the interval test, both fixed-length theorems
and signed decoding. For hardware, apply the
[network theorem](../../Pinwheel/Collective/BookingNet.lean)
to the joint approvals. Its launch, service, drain and timing
hypotheses still apply. The numbers here count dates. A date
uses m symbols on X and the script also has overhead.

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

## How much is a wait position worth?

Allow **any periodic subset** of the k ≥ 2 positions to offer
waiting. In the actual guard we can restrict to any subset of
even phases by keeping the other approvals open. Other subsets
are mathematical experiments. At least one position is needed.
Keep the study's proof and search budgets, with fewer than
two million live maps per partition for the direct word checks.
Compare extreme placements and the two translation conventions.

For each q from 0 to k−2 consider intervals of length

```text
L(q) = n−k+2+2q.
```

* With a start translation alone, **every** such interval must
  contain at least q+1 waiting positions.
* With both translations, **some** such interval must contain
  at least q+1 waiting positions, separately for each q.

Both tests are necessary and sufficient for a uniform duration n.
If a test fails, even variable programs of at most n dates cannot
handle all targets. [Cycle](../../Pinwheel/Collective/SynthesisCycle.lean)
constructs the cumulative counts and a start of maximum displacement.
[Capacity](../../Pinwheel/Collective/SynthesisCapacity.lean)
and [Offsets](../../Pinwheel/Collective/SynthesisOffsets.lean)
prove the first test. [Rotate](../../Pinwheel/Collective/SynthesisRotate.lean)
proves the second.

To see the change in quantifier, set the maximum displacement
to n by an input adjustment. Pick b with F(b)=b+n. In the
period b ≤ j < b+k, an obstruction from h ≤ j must have h>b.
Otherwise the separation from b to j and the speed limit on
changes between h and b already imply constraint 2. Set
q=C(b+1,b+k−1). It suffices that the single interval

```text
[b+k−1−q, b+n+q]    (both ends included)
```

has q+1 waits. Indeed replacing the left endpoint by h can
remove at most C(b+1,h) positions and replacing the right by F(j)
at most C(j,b+k−1). There are still at least C(h,j)+1 waits.
The same argument repeats every turn. With both translations
we can choose where that one interval falls without changing
the displacement, by simultaneously shifting the input and
output coordinates. With only the start adjustment its location
is fixed once the maximum displacement is set to n.

For necessity choose a plateau from b to h=b+k−1−q at height
b+n, then q steps of slope one, then the jump to the next turn.
For this target the indicated interval is exactly [h,F(b+k−1)].
Any shortage violates constraint 2 at the shortest possible
duration n and therefore also at greater lengths. If another
start adjustment gave a smaller maximum displacement, prepend
all-advance dates to recover the impossible map. With two
translations, use q for which every location fails and observe
that decreasing the displacement can only shorten the interval.

Equivalently, let D(d) and A(d) be the greatest and least
distances from a waiting position to its d-th successor in
the infinite periodic sequence, with A(0)=0. An interval with
at most q waits can extend from just after one waiting position
to just before its (q+1)-st successor. Its greatest possible
length is D(q+1)−1. The shortest interval with q+1 waits
has length A(q)+1. Hence the least durations are

```text
T = k   + max { D(d) − 2d | 1 ≤ d < k }       start only
U = k−1 + max { A(q) − 2q | 0 ≤ q ≤ k−2 }     both
```

One wait gives T=k²−2k+2 and U=k²−3k+3. With all positions
available both are k−1. At the
[even positions](../../Pinwheel/Collective/SynthesisEven.lean),
every pair of consecutive positions includes a wait. Some
singletons do and some do not, giving T=k and U=k−1.
The Lean results use the interval form and specialize it
to the even alphabet. The two distance formulas above are
the corresponding counting argument.

### Can a program consist of timed holds?

Given a permitted interval for q+1 waits between the fastest
trajectories, assign one place to each distinct destination.
Try moving each trajectory at full speed except for **one**
contiguous hold. If this works, a waveform can be described by
at most k−1 intervals even when the duration is quadratic in k.
Analyze what has to be sent to the engine separately. Search
for counterexamples to a one-hold implementation of arbitrary
shortest programs, with and without the interval hypothesis.
Use small-period words under the same search budget. Include
programs at both translation bounds in the connected scheduling
panel, priced as normal calendars and with the offsets visible.
Keep the existing digital booking budget.

### Price of a veto

Fix the complete progress function and duration. Charge one per
checkpoint bit actually held at zero in the **joint** calendar.
A minimal calendar in this sense might still send every bit and
need several vetoing senders. Clocks, wire transitions and joules
are separate costs. Compare the existing compiler, pruning unused
denials and a direct interval constructor. Use the same direct
search limits and include the exceptional split wait. Keep earlier
panels unchanged for comparison.

Test a proposed exact cost. Keep only the rightmost input from
each equal-output class on the integer cover, i.e. every i where
F(i)<F(i+1), one period's worth. For a word of length n, sum
n+i−F(i) over those inputs. Can deleting every denial that none
of them uses ever change the resulting map? Can counting their
occupancy of all permitted waiting positions, even on dates they
move, explain the long-run speed threshold?

The [timed holds study](collective-holds.md) gives the construction,
the split-pause counterexamples, the minimum denial argument and
the connected comparison. It also checks the universal durations
over every nonempty wait subset through five positions.
