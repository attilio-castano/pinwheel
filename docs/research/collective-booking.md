# Can the bus solve a scheduling problem?

## Discovery and test

In [the density search](collective-union.md#costs-of-exporting-a-result),
one of the fastest ways to test membership was rejected for a
data-dependent price. Look at the actual transitions instead.
At `624fd9e9`, try three-symbol blocks A B 0, starting at
index 0 in the existing [pair of feedback guards](collective-feedback.md).
A and B are distinct questions. Each participant supplies two
bits for each date. A is high when **everyone** allows a booking
to start on that date. B is high when everyone allows one to finish.
A start cannot be revoked and an early finish is ignored. Treat
the interior as a required duration, with no other permission
needed in the interior. Resource conflicts are modeled by
disjoint closed intervals, at most one reservation at a time.
Ignore an unfinished interval when stating the objective.

| Start | Condition | Next | C,E used |
| --- | --- | --- | --- |
| 0 | A false | 0 | 2,1 |
| 0 | A true | 6 | 2,1 |
| 6 | any | 15 | 2,1 |
| 15 or 26 | B false | 26 | 2,1 |
| 15 or 26 | B true | 0 | 1,1 |

Conjecture that the lost matches equal **the largest possible
number of bookings** among all lists of disjoint intervals
with approved endpoints and at least three dates each. The chip
takes one path. Show why that path attains the optimum and give
counterexamples to nearby rules. Compare with enumerating all
possible intervals and with the best obvious linear algorithm on
the already combined data. Ask what each participant, or the
reader, must actually know. The two compressed answers may not
suffice to recover the schedule itself.

## First protocol

Send `11010` including launch, one A B 0 per date and no end
command. After launch the four remaining bits of the header
should cost 2,2 and reach 0. If there are k dates, try C and
E budgets 3+2k and 3+k. At data end the reserves should be
1+count and 1. Predict the C delay to be 5, 7 or 9 plus
six times the optimum. E should take 20 ticks with an open
booking, 21 for no bookings and no open one, 22 after at least
one completed booking and no open one. This would permit a
single C timestamp relative to the end of data to give both
the count and whether the lane is empty. Check the distinction
between dates completing an interval and dates available to
start one. A simultaneous finish and restart at the same date
is excluded.

## Questions

1. Can we emit the actual decisions as well as the optimum
   without extra data symbols or an active host? Check the
   sampled signals before, during and after each phase. Does the
   faster clock help? Distinguish a pin event from one captured
   by a legal receive program.
2. Seek a fixed ending that reports optimum, one of three live
   states and perhaps other statistics robustly. Charge the extra
   symbols, matches, load limits and time. Check all three reading
   errors including the reference. Try an instantaneous state
   measurement that lets computation continue.
3. Derive a compositional rule for scheduling. What small
   boundary object summarizes a whole time interval? Can another
   scheduling policy run on the same fixed pins? Vary the policy,
   minimum length, reset and closing conditions, and the
   accounting. Does any variation defeat the greedy optimum?
4. With the same pulse model search for shorter programs than
   three symbols per date, with two independent local answers
   per date. Compare to an ordinary dedicated controller with
   wired consensus. For deterministic serial publication count
   a worst case using [Blackboard](../../Pinwheel/Collective/Blackboard.lean).
   A centralized scan already gets one bit of agreement per wire
   round. Price that alternative too.

## Limits

Start with raw transitions, Lean and independent enumeration.
Use the [initial allocation](collective-protocols.md#initial-allocation).
Allow up to two million live search states per partition,
one main search and bounded proof builds. First compare a
handful of short cases to all legal schedules and exhaustive
small bit strings. Test large examples against an independent
dynamic program. Record proposed pin tests and their expected
answers, size and controls before using the existing pin runner.
Wait for the full gate tour before running any new simulation.
Use fresh tags under `build/collective/`. Keep the RTL, entry,
pad assumptions and public interface fixed.

## One guard and a possible algebra

An index q = k·count + stage, with stage 0 free, 1 newly
started, k−1 ready, seems to advance by one exactly when
enabled to make progress. At the first position in a turn
test A, at the last test B, advance automatically everywhere
else. One day then gives a nondecreasing map of integers,
commuting with addition of k. This is exactly the type of
lift found in the [single-guard study](collective-cycle.md).
Investigate whether the **unreduced** lift explains the
optimization property. Compare it to the high-water mark of
all legal schedules. Ask which lifts days can generate, whether
all appear up to a common number of turns, and whether lifts
can summarize a block in constant space for a fixed k.

Try to move the scheduling calculation onto one guard, charging
the endpoint approvals and all bindings under AND. Keep the frame
independent of the choices. Compare constant, A, B and A AND B
symbols. Allow either polarity and a fixed boundary. If a full
approval always advances the progress by one, follow its orbit
to obtain candidate phases. Test all other inputs against the
required update. Look for a telescoping charge identity across
the cycle as well as a phase identity. Compare to sensing every
boundary and counting locally. Use the same bounded raw search.

In the original two-guard version, the first raw checks give
a stronger target. At guard tick 9 of a date (0 through 11),
U seems to give occupancy **after** and V occupancy **before**
the date, even in the last date with minimal reserves.
At tick 4, U gives the earlier occupancy. Can all participants
read out the actual decisions by receiving their own U signal
at ordinary TX sampling times, and sending two fixed low bits
into the drain? Test an independent listener delayed to tick 9
as well. Include pending last bookings in the check.
