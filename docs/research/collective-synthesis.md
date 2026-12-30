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

## Results to check in Lean

Here is the proposed criterion implemented by
[the compiler](../../scripts/collective/booking_maps.py). Write
C(h,j) for the number of strict increases in F from h up to j.
There are j−h such steps in total. Let W(x) count waiting
positions strictly before x, with W(0)=0. Extend to negative
arguments using W(x+k)=W(x)+m. Waiting positions are even
residues modulo k.

1. Length n must be at least max(F(j)−j).
2. For **every** h ≤ j, if W(F(j)+1)−W(h) ≤ C(h,j), length n
   must be at most F(j)−h−C(h,j).

There is no other obstruction in the proposed criterion. The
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
k required increments around one turn. The proof target includes
agreement of this update with the bound.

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
