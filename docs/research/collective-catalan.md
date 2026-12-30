# Programming different functions on the same wire

[Timed holds](collective-holds.md) used a public function.
Return to the distributed question. Each participant has a
private rule on a totally ordered set of k levels. Can several
participants apply **all** their rules to an unknown state, then
send it directly into the next round of choices?

## Test and scope

At `e34197c1`, hold the booking setup and guard instruction fixed.
Use functions A with 0 ≤ A(i) ≤ i for 0 ≤ i < k, in nondecreasing
order. These rules form a known algebra. Reverse the order of
the k states to get the extensive transformations with pointwise
maximum in [Gusev and Volkov, Sections 1.1 and 1.2](https://arxiv.org/pdf/2510.05045#page=3).
Here we use pointwise minimum and evaluate compositions in
chronological order. Check these two equations, where E is
the emitted vector of checkpoint bits.

```text
E(min(A,B)) = E(A) AND E(B)
state after E(A) then E(B), from i = B(A(i)).
```

Charge the carry between frames. A fixed-length block advances
a known origin by n, so later encoders must use the correct
origin modulo k. Nobody should have to observe the intermediate
state. Test whether the set of **variable** wire positions
has size k(k−1)/2, and look for a matching lower bound with
precisely stated assumptions on the encoders. Separately count
all symbols, including fixed ones, the final return date, the
ports, commands, repetitions and clock rates.

### Proposed construction

For a frame starting at b, input i means position b+i and
output j means b+n+j. For every 0 ≤ j < i < k impose the clamp
A(i) ≤ j if that condition holds in the private rule. Place
the clamp at the j-th successor of the first waiting position
at or beyond b+i−j, with the zeroth successor the position
itself. Call it p. Veto that position on dates

```text
[p−b−i, p−b−j).
```

Positions are reduced modulo k on emission. The test from
[the universal duration calculation](collective-synthesis.md#how-much-is-a-wait-position-worth)
suggests b=0,n=k−1 for a single frame and n=k for arbitrary
starting alignment. Try fusing the latter into one continuous
transfer. For equal positions with different intervals, take
the union of the denials. Seek a direct permutation of the
threshold tests into the required slots. Check membership in
the interval, agreement for every starting state and whether
the original action decoder remains usable. Look for a
counterexample if the waiting opportunities or the origin
are changed. Examine a larger chain to allow rules that can
increase the state as well.

### Evidence plan

Start with independent finite actions and the executable engine.
Enumerate all rules at small k and all pairs through k=7.
Count distinct slots, check intervals, composition and the exact
number of useful bits. Keep below two million live maps per
partition. Allow larger randomized checks with recorded seeds.
Use the same Lean budget as [synthesis](collective-synthesis.md)
for the general construction. Compare against private messages,
anonymous wired resolution and serial interaction only where
a model and a lower bound support the comparison.

Try a useful multistage problem, including a case where combining
per-sender answers after the fact would fail. Price against direct
transmission and a host calculation. First use simultaneous Lean
source. A separate comparison may then use up to two million chip
edges per model, on unchanged RTL and the zero-delay frozen
guard-03 gates. Keep the existing one-job, four-simulator limit,
fresh tags, checks for input changes and stop on discrepancies.
These experiments use ideal digital inputs and outputs.

### Alignment and cost

Try b=1 for the Boolean alphabet of odd width k. Use two short
frames of k−1 dates, followed by k dates per layer. The origins
are then 1, 0 and k−1 modulo k. This makes the normal start at
physical phase zero mean logical input k−1. Charge the signed turn
in the final decoder. Check optimality when each block has to
serve every rule from every state with a fastest reference. Count
all other input and output phases on a panel. Use RX to inspect
the trajectory of just the zero-phase guard.

Try a routing problem with several providers per step. Each offers
a monotone arrival-time profile. Use the reversed order so a
larger state means an earlier arrival. Minimum gives a worst case.
Also investigate taking the earliest offer and the extent to which
it can avoid broadcasting intermediate choices. Use synthetic
times and no operational routing claims.

### Timetable version

Choose a horizon h of discrete labels 0,…,h−1, with the last
meaning unreachable. On each leg a sender privately supplies
a nondecreasing arrival function F with F(i) ≥ i. Take public
delay bound B=h−1 or smaller when all F(i) ≤ i+B. Place logical
input i at B+i and output F(i) at F(i) on an odd chain of at
least h+B states. Extend outside the encoded input interval with
0 below and h−1 above. The whole rule now decreases. The next
frame must move the input origin back by B to preserve the logical
time computed by this one.

With earliest arrivals and waiting allowed, the best result of
each leg is a sufficient state. Seek a path that must switch
senders. Recover the path of arrival times at each sender from
RX. Each can identify its own matching offers, including ties.
No sender should need to upload a chosen route or see any other
timetable. A fixed choice per layer is allowed. Count both
all transmitted symbols and private variable positions. Include
the cost of the enlarged chain in comparisons and try reducing
it. Explore how much information can be folded into the return.
Do not infer secrecy from distributed execution.

## First results

[The compiler](../../scripts/collective/catalan.py) emitted 104,349
single-rule frames in the [direct checks](../../scripts/collective/catalan_search.py).
For k=2 through 6 these include every nonempty subset of wait
positions and every alignment at the start-only universal
duration. There are additional tests on the even positions at
odd k from 3 to 9. At k=7 all 429 rules were tested in all
184,041 ordered pairs. Including k=3 and 5 gives 185,830 pairs.
Each check tests simultaneous combination and an independently
aligned second execution. The direct threshold permutation
agreed with the literal interval construction on every frame.

Only bases 0 and 1 modulo k admitted k−1 dates in the regular
alphabet. An earlier routing pilot that required only an even
central residue failed for k=13 and b=−6. Radius one contains
only one wait at residues 5,6,7. The two shortest alignments
place the center at one of two consecutive waiting positions
across the seam.

In [the connected source tests](../../scripts/collective/catalan_pins.py),
two providers supplied A=(0,1,1,1,3) and B=(0,0,1,2,2).
Changing when they sent those rules changed the operation.

| Timing | Result at logical starts 0…4 | Local path from 4 | Bits per provider |
| --- | --- | --- | ---: |
| Together | 0 0 1 1 2 | 4 2 | 15 |
| A then B | 0 0 0 0 2 | 4 3 2 | 27 |
| B then A | 0 0 1 1 1 | 4 2 1 | 27 |

The unused sender on each sequential leg issues the identity.
The two providers' individual final functions are identical
between the two sequential runs. The combined answers differ.
Five guards started at staggered times on the same X. Each
sender listened only to the guard starting at physical phase zero.

[The routing application](../../scripts/collective/arrival.py)
uses a single guard for eight legs, eight providers, eleven
time labels and 21 phases. All eight report unreachable on
their own. Together they arrive at time 8, using a different
provider on each leg. Cancel the second express and arrival
moves to 9 using the later offers. In each case the path of
earliest times came back to each sender through RX, after a
single 1,816-bit transmission per provider, 517 commands across
all nine ports and 16,513 clocks from reset through release.
BUSY fell at 15,163 and 15,159 respectively in the runtime
scripts. A later arrival label means more progress and an
earlier stop. The controller performs no intermediate routing.

The eight-leg example permits 8⁸ syntactic choices of providers.
Many choices are infeasible. A centralized dynamic program also
avoids enumerating the choices and the sparse timetable would
be cheap to send. The result is evidence of a distributed
computation with one round of transmission. It gives no speed
advantage against a centralized timetable service.

Other checks cover every ready time for a smaller example, a
missing connection, a shared winning offer, and a two-clock
transfer. In the bounded example, seven labels and the guarantee
of a delay of at most two allow nine phases. Both providers
match the first leg. The final profile is (3,4,5,6,6,6,6),
with 6 denoting unreachable. The return does not break ties.

### Replay

```sh
PYTHONPATH=scripts python3.12 -B -m collective.catalan_search
python3.12 -B -m unittest test.test_collective_catalan
python3.12 -B scripts/check-collective.py --tag "$NEW_TAG" \
    --suite rules_series --suite itineraries \
    --netlist "$GUARD_NETLIST" --models "$IHP_MODELS"
```

Use [the same tool setup](collective-booking.md#repeating-the-pin-comparisons).
Expect 432,724 chip edges per model. Compare the nine full
trace hashes with `catalan-source-02`.
