# Programming by timed holds

A surprising economy in the [inverse problem](collective-synthesis.md)
is that even a long program can have a short description. In one
real example the original 18-date compiler gave 33 zero bits out of
54. **Three** suffice to give the same answer for every possible
input stage. The connected guard stops were identical. We measure
zero bits in the combined permissions. The engine still requires
the whole stream, and the set of selected dates can change.

## Construction

Use the conventions for [two public offsets](collective-synthesis.md#what-can-a-fixed-program-length-buy).
After alignment a fastest start b reaches b+n after n dates.
It must always be moving. Between b and b+k there are k−1
other starts. Group them by destination y, giving q+1 groups.
The interval [b+k−1−q,b+n+q] contains at least q+1 wait positions
under the corresponding uniform length condition. Assign one
in order to each group. For a group whose rightmost start is h,
the assigned position x satisfies h ≤ x ≤ y. Close its permission
at residue x modulo k on dates in the half-open interval

```text
[x−h, x+n−y).
```

Leave every other permission open. This is the entire program.
Every trajectory within this group advances at full speed until
it reaches x, waits there until x+n−y and finishes at y.

Why is there no conflict? At time t all these trajectories are in
[b+t,b+k−1+t]. An active hold is in this same window, so reduction
modulo k cannot introduce a different active position. While a
group is held, every earlier group is still to its left. Its
assigned position is smaller, and if it already left its hold it
has reached at most its destination minus n−t. Every later group
is to the right, since both its first possible start plus t and
its assigned position exceed x. The fastest start is at b+t < x.

[The compiler](../../scripts/collective/holds.py) uses O(k)
integer operations to choose the offsets and describe the holds
given a duration that meets the test. It takes O(k²) to compute
both universal durations with the direct distance formulas.
Expanding the description for the guard still costs one date
of m symbols at every step. Restricting the program to one
permitted checkpoint on a five-stage guard is done by opening
the other two every day.

### One pause can cost extra time

The shortest program for (2,3,5,5,6,7,7) has three dates. The
unique solution among 4,096 words is 0110, 1001, 0110, in
checkpoint order. Start 6 stays at 6, moves to 7 and stays there.
This requires **two** pauses. The interval construction above
is for universal durations. A rejection below those thresholds
does not exclude other words. Use the exact-length compiler
for that question. The same phenomenon occurs with a single
wait position in the five-stage example (5,7,9,9,10) at length
seven. Of the 128 possibilities exactly one works.

## Minimum number of vetoes

The right boundary of an output group has an additional use.
Fix a feasible target F and duration n. Let I contain the i in
one period for which F(i) < F(i+1). Include the last-to-first
comparison on the integer cover.

```text
minimum vetoes = sum over i in I of (n+i−F(i)).
```

Each summand counts all the waits of that trajectory. Distinct
members of I cannot meet modulo k at any time. They have distinct
final phases and a common deterministic future at a meeting.
Thus every program incurs at least this many zero bits.

From **any** word delete every denial that none of these trajectories
uses. Their paths are preserved by induction. Every other start can
only get farther because each edited date is pointwise larger and
order preserving. It cannot pass the rightmost start with its
destination. Hence all answers are unchanged. This achieves the
lower bound and works across a period boundary. The sparse
construction also attains it since each hold is used throughout
by the last start in its group.

The Lean proof uses [right boundaries](../../Pinwheel/Collective/SynthesisBoundary.lean),
[the charge for one date](../../Pinwheel/Collective/SynthesisVeto.lean)
and [pruning](../../Pinwheel/Collective/SynthesisPrune.lean).
`lowerPrice` and `exactPrice` apply even when n is greater than
the shortest duration, for any periodic choice of wait positions.
`prune.same` and `prune.optimal` verify the construction on lists
of periodic letters. They do not verify the Python code.

## Direct checks

Run `PYTHONPATH=scripts python3.12 -B -m collective.hold_search`
and `python3.12 -B -m unittest test.test_collective_holds`.
[The search](../../scripts/collective/hold_search.py) independently
propagates maps and minimum denial counts, using every letter.
For every length through the larger threshold it checks exactly
when all classes are covered. Start translations normalize by
moving the maximum displacement to zero. Both offsets then allow
simultaneous rotation of domain and codomain. At each threshold
it additionally compiles and checks every normalized target,
including the single-pause guarantee and the cost.

| k | Wait subsets | Largest layer | Price checks | Sparse programs |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 3 | 4 | 19 | 18 |
| 3 | 7 | 21 | 273 | 140 |
| 4 | 15 | 100 | 3,328 | 1,050 |
| 5 | 31 | 450 | 38,255 | 7,812 |
| 7 | even only | — | — | 3,432 |
| 9 | even only | — | — | 48,620 |

The last two rows check compilation, price against the formula
and pause structure. They omit direct enumeration of all words
except for the small split-pause example.

## Connected source comparison

The optional `timed_holds` suite uses the
[panel setup](collective-booking.md#source-results). Two providers
share the denials. The guard images, receiver service policy and
stage count are held fixed within each comparison. Input and
output offsets are recorded as s and e. Cold clocks include
installation and all releases.

| Target and adjustment | s | e | Dates | Denials | Bits per provider | Last guard stop | Cold clocks |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| AB, original exact compiler | 0 | 0 | 18 | 33 | 57 | 819 | 2,242 |
| AB, pruned | 0 | 0 | 18 | 3 | 57 | 819 | 2,242 |
| H, add a turn | 0 | 5 | 9 | 4 | 30 | 607 | 1,978 |
| H, start only | 1 | 0 | 5 | 4 | 18 | 511 | 1,970 |
| H, both | 6 | −6 | 4 | 4 | 15 | 491 | 1,970 |
| J, only checkpoint 0 may wait | 0 | 0 | 17 | 4 | 54 | 795 | 2,242 |
| J, same restriction, both | 1 | −5 | 13 | 4 | 42 | 699 | 2,242 |
| J, all checkpoints, start only | −12 | 0 | 5 | 4 | 18 | 499 | 1,970 |
| J, all checkpoints, both | 1 | −14 | 4 | 4 | 15 | 479 | 1,970 |

AB is (17,19,19,19,22), H is (1,1,6,6,6) and J is
(17,17,18,19,20). The J programs use the two universal durations
for each alphabet. To see the cost of the restriction directly,
follow the four holds for the start-only version. With one
checkpoint available, close it for a single date at 4, 8, 12
and 16. With all checkpoints they fit into dates 1 and 2. The
separate seven-stage split-pause case also returned its target.
These results concern how to program a **public transformation**.
They do not allow a party to discard unknown private vetoes.
