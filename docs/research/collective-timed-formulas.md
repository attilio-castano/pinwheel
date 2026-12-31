# How much logic fits in one arrival time?

Opened at `763b3064`. The [return calculation](collective-hall.md)
suggests a language with just one dynamic value. A stage
waits until it has an incoming release and nobody is
blocking the line. Its own release stays high. The next
stage can start without a host ever reading the value.

## Model and comparisons

Consider a positive Boolean AND/OR formula, each input at
one leaf. All leaves are essential and independently
chosen. Permit exactly one optional half-open blocking
interval per input, active when the bit is one. Assign
each interval to a stage. A stage takes a date s, closes
the union of its active intervals, and returns the first
unblocked date ≥ s. The output starts at 0. Accept when it
reaches K. All intervals have integer endpoints in [0,K].
The chronology, grouping and endpoints are public. No other
information passes between stages. Model constants and
repeated inputs separately.

Charge two resources:

* K transitions, i.e. K+1 distinct dates including zero.
* B sequential waiting guards, with arbitrary fan-in on
  a passive net. Count transmitters, strobes, connections,
  loading and command costs separately.

Try to minimize both simultaneously. Compare the result
to a naive serial evaluation, one passive union encoding
a CNF, and a direct Boolean circuit. The
[earlier closure price](collective-closures.md#exact-price-of-the-pair-trigger)
has a different contract, including preserving all the
original data bits. The [formula communication bounds](collective-formulas.md)
charge serialized communication without free timing.
Neither gives a lower bound here.

## A proposed exact compiler

Normalize by flattening adjacent gates of the same kind.
Try the following costs on a tree of essential leaves.

1. K is one plus the number of binary ANDs. At a leaf use
   one slot. At AND use the sum of child spans. At OR
   share both endpoints and separate the internal dates
   in child order.
2. One stage for a leaf. At AND fuse adjacent boundary
   stages. At OR put non-leaf children in disjoint blocks
   in series. Single leaves can bypass them in parallel.
   Thus B = 1 + Σ(Bᵢ−1) at AND, B = max(1, Σ Bᵢ over
   non-leaf children) at OR.
3. Test correctness both from zero and under substitution
   into larger programs with shifted and stretched dates.
   Check the resource recurrences against actually emitted
   intervals, not just expression counts. Try to find
   small cases where a different order or a non-tree
   implementation beats either number.

For a lower bound, follow the necessary jumps of a minimal
accepting assignment. Every true input must make progress.
At an OR, can two different children have the same internal
date or an essential internal jump in the same stage? Try
splicing a proper prefix of one minterm and a proper suffix
of another. At AND every pair of leaves in different children
can occur together. To price stages, inspect the possible
residual functions of a suffix. They must form a chain
across any fixed stage boundary. Can two independent AND
factors both distinguish multiple nonzero residuals across
the same boundary?

## Device target

One unguarded two-word image per leaf, controlling only
the time of one START. A false interval can be placed
before the event instead of removed. Keep *all* instruction,
command and response bytes identical while changing inputs.
Seek four clocks per date and five per stage with a one-tick
path budget. In particular try trigger at t or t+1, final
release at t+4 or t+5, visible to the next guard by t+6.
Check the previous aperture at t+1 through t+3 and the
initial low drive. Try to break the margins with an isolated
fault. Compare simultaneous source traces to predictions
using only local command scripts and the passive wiring.

## Limits

Use deterministic finite searches, up to two million live
states per partition, at most 150,000 pulse simulations and
five million chip edges for source runs including failures.
One search or simulation at a time, single-threaded proof
development. Use the existing runners, fresh names in
`build/collective/` and at most four replay workers. Decide
on RTL and functional cell evidence after the source runs.
Preserve negative cases and all earlier attempts. No change
to guard-03, no external actions, no physical claims.

## Two extensions to test

At `63b70d07`, before generating schedules, try two harder
outputs with the same budgets.

* Return the **first** true rule in a priority list of
  independent formulas, or none, from the last date alone.
  Can we reserve one distinct successful date per rule,
  with no additional waiting stages? As a control, allow
  the opposite polarity. Earliest agreement of two sets
  is easy if a false bit blocks its own date. Look for
  nested formulas where both direct passive encodings are
  costly. Report both alternatives.
* A graph on the inputs specifies which pairs suffice.
  Find the exact class when each sender can block one
  interval. Conjecture a connection with intersections of
  two Ferrers relations. See [Sen, Das, Roy and West,
  Theorem 5](https://www.dwest.web.illinois.edu/pubs/intdig.pdf#page=12).
  Try to discover when one can exchange guards for dates.

One more timing target is to price a **local** interface
that guarantees the same one-tick uncertainty at each
handoff. Count the first and last tick seen by a receiver
under independent delays. Compare the proposed four ticks
per date and five per stage with the optimum under that
interface. This would be a bound for a particular contract,
not for every use of the device.

## The five-clock handoff

Let t be the first date of one receiver. Its strobe is
a [one-low, two-high stream](../../Pinwheel/Collective/TimedPhase.lean).
The repeating word includes an extra low tick. Drive
from t−2. At each date t+4j the two high ticks and a
possible one-tick delay give **one guaranteed opportunity**
at offset 1 and three possible opportunities, offsets 0
to 2. The last tick of each four is always closed.
A later receiver can share the strobe if its t differs
by a multiple of four.

An active sender vetoes [a,b) by sinking from t+4a−2
through t+4b−2, inclusive. The extra low tick matters.
Even at b−1 the last possible poll sees low. At b the
core poll sees high. An inactive sender makes exactly the
same transmission earlier, finishing at least two ticks
before t. This is a timing input, with its own host service
and wire. It costs no varying packet bits.

A [guard](../../Pinwheel/Collective/TimedWindow.lean)
starts at t−6, drives low from t+1, and waits for both
a free line and the strobe. Suppose the first available
date is j. With δ equal to zero or one it triggers at
t+4j+δ, releases the line and gives its BUSY fall at
t+4j+4+δ. Its [pulse and the following idle](../../Pinwheel/Collective/TimedEdge.lean)
are both open. Tapping the release lets another stage
use it without reading or decoding that date.

For a period P and a stage offset S, require every
possible delay and poll offset to reproduce the same
aperture at the next stage. The latest release at 4+1+1
must reach its core at S+1. At the preceding date, its
last possible poll at S+2 must miss an earliest release
at P+4. Thus

    5 ≤ S ≤ P+1.

[frontier](../../Pinwheel/Collective/TimedHandoff.lean)
proves necessity and sufficiency for that step signal.
At P=4, S=5 the actual guard recreates the input for any
sequence of choices of the current or previous tick. Only
the strobe and this regeneration model have been priced.

[operate](../../Pinwheel/Collective/TimedGate.lean) gives
the first-free rule on a passive net. [Linked.observe](../../Pinwheel/Collective/TimedPlan.lean)
does the induction for any nonempty chain. With B guards
the last edge is at

    t + 5(B−1) + 4j + 4 + δ.

The proof assumes the indicated raw pin contacts,
launches, signal windows and final-command conditions.
It handles delays varying even between ticks. It does
not include rise times, fanout, unsynchronized clocks
or a proof of host software.
