# When can two programs use the same wire at the same time?

At `282751c5` the [two-site reader](collective-readback.md#a-two-site-reader-reaches-both-minima)
uses three slots. Two such readers can destroy one
another's information in the same three slots.
Yet an [exclusive choice](collective-priority.md)
can run many programs on exactly the same dates.
Find a composition test between those extremes.

## Contract to test

Give each program separate sites, local offers,
listeners and the same number of slots. Within
each program allow arbitrary correlation between
inputs, offers, listeners and initial states.
Inputs of **different** programs vary independently
over specified nonempty families. First fix every
local program's renewal schedule across inputs.
The compiler may choose **new common markers**,
also fixed before execution. Any active speaker
can supply a vote at its time, as usual.

Require both programs to run just as if they were
alone, at every step. Preserve the four local
timing classes on every site. This should preserve
both individual bills as well. Expect the union
of public answers, so any unprotected observation
may change. Protect individual A or B bits if a
caller needs them. The meter and eventual transport
of those observations are separate questions.
Read the consequences for deadline, installation
and timing tolerance only after lowering the result.

This is a strong contract. If a program only
needs the final result, a temporary corruption
might repair itself. When two inputs are correlated,
e.g. one makes the other completely inactive,
we may need a different proof. Keep examples of
both failures of necessity.

## Interval hypothesis

At each of A and B the wire has three levels,
ordered by the earliest possible contact.

1. Nothing.
2. Renewal marker only.
3. Real vote. Any marker underneath is irrelevant.

Fix the incoming phase and local listener. Is
the inverse image of each intended outgoing
class a **product of intervals** of these levels?
Try changing one side at a time. Could two
unacceptable changes repair each other?
Find the answer for the four continuation
classes, then check what changes for exact
detector times or just the ready bit.

If this holds, make a small interface that can
be checked without knowing any other component
when summarizing one. For each time collect

* whether an offer can become a real vote,
* whether it must, and
* the common interval on all cases of local
  silence, including any local read requirement.

One component's possible vote should have to
fall in the interval of each other. Where joint
silence is possible, its fixed marker should be
allowed by every interval. Try deciding whether
a choice of common markers always follows from
**pairwise** compatibility. Count the necessary
summaries and distinguish all of them by concrete
environments. Test separately when the observer
only asks if a placement exists, and when the
observer wants every valid marker setting. Look
for a partial commutative operation and decide
whether idempotence survives.

## Comparison

Follow the [small comparison limits](collective-language.md#comparison-contract).
One proof thread during the connected run.
Use the existing update, composition, program
and packet interfaces. Aim for a model theorem
covering arbitrary widths and durations. Test
a scheduling algorithm against small exhaustive
joint searches including all marker choices,
then compare the actual Flow programs, bills
and raw pin tapes on useful examples. Count
work to produce the local summaries. Compare
with separate ports and serial execution where
those are legal. Keep any rejected placements
with their smallest witnesses. Do not infer
an electrical fan-out or clock guarantee from
these checks. No additional connected replay
planned here.

## A partial product

[The detector rule](../../Pinwheel/Collective/FlowBand.lean)
has the rectangle property, both for continuation
classes and for exact phases. For example, starting
in phase 4, any A vote returns to 4. A renewal
alone sends it to 5. Only if neither arrives does B
matter, and then only a listened-to vote counts.
The other cases give the same product form. Each
side is convex in the order above. Merely preserving
readiness breaks this rule. In phase 5, replacing
an A marker with a B vote stays busy. Removing the
A marker alone wakes this site. This difference
matters to the next interaction.

At one time, write **V** for possibly voting and
**S** for possibly silent. Take the intersection I
of the acceptable levels when silent. Take the full
interval for an empty intersection of requirements.
A protected local answer forbids a vote in I when
silent. The original marker belongs to I because it
was fixed. If I admits a vote, it admits renewal by
convexity. Several sites matter. Even if an individual
B listener cannot require just the renewal in the
four-class model, a phase 6 sleeper and a ready B
listener together can.

[Share.fits](../../Pinwheel/Collective/FlowPort.lean)
(in namespace `Flow.Share`, theorem `fits`) gives
the test for two independent components.

* If one has V, the other must admit a vote.
* If both have S, the chosen marker level must
  belong to both intervals.

The joint profile has V by disjunction and S by
conjunction. Intersect the intervals if S holds.
Otherwise every level is allowed. This is the exact
profile obtained by pairing local requirements over
the product of the inputs (`parallel_eq`). Check
compatibility before forgetting either component.

[Parallel composition](../../Pinwheel/Collective/FlowParallel.lean)
with **existence** of marker settings is a partial
commutative monoid. Empty space can always join.
Both parenthesizations have the same domain and
answer. Sharing a program with itself is legal iff
V implies that I admits a vote. Whenever defined,
the square gives the original profile. The wire is
idempotent, yet a second independent instance of
the same code can invalidate the first.

Even an arbitrary family needs only **pairwise**
compatibility (`all_pairs`). The vote test is
pairwise. Every pair can choose a common setting in
the two-element set of markers. If somebody refuses
absence, all must accept renewal. Conversely, if an
always-voting program hides the marker from the
entire group, every other program must admit a vote
and hence renewal. This last implication uses
convexity. Pairwise checks for a *prescribed* marker
would be too strong. With a forced voter present,
two dormant sites that both require renewal when
silent can safely share even without that marker.
Remove the forced voter and both sites wake.

Use `extend` to add a program to a compatible
group. Each component still has its own input.
Changing a common marker at an internal merge must
remain possible. Fix the marker for execution only
when all requirements are known, including reads.
The proof so far is local to one voting time. The
next question is whether the profiles at each time
can be obtained from isolated runs.
Local `flow-proof-263..265`, standard axioms.

## Isolated execution suffices

Yes. [Event](../../Pinwheel/Collective/FlowEvent.lean)
builds a row at each time from one isolated input,
using the actual phase, offers, listeners and read
requirements. `left_sound` and `right_sound`
supply the interval contracts above for a nonempty
input type with fixed local markers. The proof
permits masks that vary across the inputs. Whether
a particular meter can obtain those bits is an
additional obligation.

[SharedStep](../../Pinwheel/Collective/FlowSharedStep.lean)
uses disjoint sets of sites, both banks of offers,
their own listeners and one new marker pair.
[SharedWord](../../Pinwheel/Collective/FlowSharedWord.lean)
does this at every slot, with **one** local input
chosen for the entire program. It can determine all
the actions on that side. The chosen markers are
the same for all inputs. All schedules here are
aligned and have the same finite duration.

* `Share.independent` is an equivalence. The two
  local summaries at each time accept a prescribed
  placement iff running the joint word preserves
  every chosen read and the projected state of every
  site after every slot, over all pairs of inputs.
  The projection is either exact or the four
  continuation classes. This equivalence alone
  needs no restriction on the isolated markers.
* `Share.outputs` gives both charges for every site,
  both final projections and the pointwise union of
  public words. This is a theorem about `Duplex.play`.
  Apply the existing credit, duration, lowering and
  wiring checks before installing a shared run.

Local `flow-proof-266..268`, standard axioms.

## How large is an interface?

For a single time at a single cut, **eleven**
possibilities if a caller asks which marker settings
work. **Eight** if the compiler can choose one.
These count signatures shared by every value of the
local inputs. They cost nothing on the real-time
wire. The programmer or the compiler has to establish
each one, including any universal claim about private
inputs.

[Alphabet](../../Pinwheel/Collective/FlowAlphabet.lean)
proves that every sound port has exactly one code.
When silence is possible, there are five intervals
and two possibilities for V. A compulsory vote gives
one more. `precise` proves that equality of the
answers in all prescribed-marker contexts forces
equality of ports. Empty space tests the two low
levels. A forced voter tests admission of a vote.
A silent observer rejecting votes detects whether
there might be one. A sleeping B site with a marker
asks whether silence is possible by trying to remove
that marker.

[Key](../../Pinwheel/Collective/FlowKey.lean)
gives the coarser alphabet. Here 0 is absence,
1 renewal and 2 a vote. The entries in the final
column indicate the distinctions that survive.

| Possible vote | Interval on silence | Compiler must distinguish |
| --- | --- | --- |
| No | 0, 01, 012, 1 or 12 | All five |
| Yes | 0 | Requires absence if silent |
| Yes | 01 or 1 | Rejects a vote, accepts renewal |
| Yes | 012 or 12, or forced | Accepts both vote and renewal |

Why can we forget these differences? A possible
speaker can only share with a partner that admits
a vote. Such a partner admits renewal. If the
speaker also admits renewal, absence is irrelevant.
If it refuses renewal it has to admit absence.
Use the following four predicates to express the
eight possibilities and take their partial product.

1. V
2. Admit a vote
3. Admit renewal
4. V or admit absence

Check the two vote implications. If both admit
renewal, use it. Otherwise both fourth predicates
must hold, and absence works. For a legal pair,
combine V by OR, the two admissions by AND. The
new fourth predicate is joint V or both old fourth
predicates. `choose`, `prefer` and `composeKey`
prove these rules. They let us retain **three bits
per time** through repeated combinations if we want
one schedule. Recompute the setting from the final
code. Do not freeze a marker during a partial merge.

`identify` and `eight` give necessity. Try four
partners. One forbids votes. One forces a vote. One
requires a marker or a vote. The last requires
absence. Their answers recover all four predicates.
This is minimal for exact compatibility with all
other sound ports. A particular application may
need fewer distinctions. It remains to check
joint realizability on A and B by actual words.
Local `flow-proof-269..270`, standard axioms.
One exploratory proof used an unbounded repeat on
a non-variable case split. Interrupted the single
stdin checker after about a minute. The recorded
proof splits each of the two variables once.

## Can small programs actually separate all these cases?

Try to realize all 11 × 11 pairs at one slot with
**two ordinary sites**, both initially ready. Use
three private cases. One exposes all possible votes,
one tests the A interval, one tests B. Only compulsory
votes have to be supplied during the tests. Use the
same three preparation slots for every profile and
input. Require identical public signals throughout
preparation, so the witnesses can really be compared
on a shared wire. Make the probe work with either
phase precision. Can the number of sites or the
length of this uniform preparation be improved?

Stay within the small comparison limits. Partition
any exhaustive replay by marker setting or phase
precision. Retain the ordinary program check. A
shared word can preserve exact states from cold
while failing to run from all incoming encodings.
If the compiler has to insert a slot to recover an
ordinary program, give the condition and charge it.

### Two sites, two inputs

We can drop the first of the three proposed private
cases. When measuring A let the other site issue
a B vote if B **can** vote. When measuring B do
the reverse. During its own test each side votes
only if forced. The following two-site program
has the same public prefix for every pair of codes
and every private bit. One site is the gauge. The
other stays ready for all three preparation slots.
Keep every marker in these slots.

| Slot | Public votes | What the gauge does |
| --- | --- | --- |
| 1 | A and B | Offers A. Listens to A for a desired 5, B for a desired 7 |
| 2 | Neither | The two markers move 4 to 5 and 6 to 7 |
| 3 | A | Listens to A for a desired 4 |

For A, use phase 4 to allow just 0 or just 1,
and phase 5 for 12. For B, use 7 in all three
cases. On either side turn off the marker only
for 0. In the probe slot make the ready partner
listen to B to narrow 12 to 1 when needed.
On either side obtain 01 by a ready listener
alone and 012 with no listeners. A forced vote
needs no sleeper. Votes during the *other* test
impose no extra listening requirement here.

[Prelude](../../Pinwheel/Collective/FlowPrelude.lean)
proves the cold start, public preparation and
probe votes. [Exhibit](../../Pinwheel/Collective/FlowExhibit.lean)
proves `Share.complete`. **All 121 combinations**
are possible without protecting any reads. The
input type has two elements. Both phase precisions
work, including 7 as distinct from 6. This also
realizes all 64 combinations of the smaller keys.
We can vary either axis of a distinguishing partner
while putting empty space on the other. For the
prescribed-marker test, choose any legal setting of
the other axis when comparing. Local
`flow-proof-271..272`, standard axioms.

### All three bounds are sharp

[Warmup](../../Pinwheel/Collective/FlowWarmup.lean)
proves the elementary size obstructions. To require
two votes there must be two sites. A possible,
non-compulsory vote needs two local input values.
The same study found a less obvious obstruction to
shorter preparation. Try to do everything with the
last pair of phases, 5 and 7. After two slots we
can already reach either of these. Even on A we can
require just absence using 5 with no marker. Why
keep 4?

* Require **12** on A. Some site must be in phase 5
  when silent. Otherwise admitting a vote implies
  admitting absence as well (`need5`).
* Require **0** on A **and be silent and completely
  indifferent on B**. Now someone needs 4. At 5
  with no A pulse or marker, an arriving B vote
  would affect the outcome regardless of listening.
  Without 4, the required tolerance on B implies
  tolerance of A renewal (`need4`).

[Share.uniform](../../Pinwheel/Collective/FlowWarmupLength.lean)
shows that a common prefix preparing these two
interfaces from cold must last at least **three
slots**. At length two, reaching 4 requires a vote
at the second A time. Reaching 5 forbids that vote.
Only the public **A votes** have to agree during
preparation. Extra sites, changing markers, private
inputs and different B traffic are allowed. This
bounds the uniform repertoire. The
latency of an individual probe may be shorter. Local
`flow-proof-273..274`, standard axioms.

## Run the interface

```sh
PYTHONPATH=scripts python3.12 -B -m collective.flow_windows
python3.12 -B -m unittest test.test_collective_flow_share
```

[Place](../../scripts/collective/flow_share.py) takes
a family per independent owner. It computes the
common markers before anyone selects a local input.
For an early and a late priority program the
[specialization](../../scripts/collective/flow_cover.py)
can wire them side by side directly. The combined
meter can read a simultaneous pair of conditions
as one conjunction.

[Executable witnesses](../../scripts/collective/flow_windows.py)
from cold realize all 121 profiles. At **each**
precision the scalar detector rule agrees on
234,256 combinations of profiles, markers and
private inputs. The 4,900 workable marker choices
occur on 2,704 ordered pairs of profiles. Recheck
the 10,816 resulting joint executions, comparing
all intermediate states. Exactly 11 single-side
signatures when the marker choices matter, 8 when
only existence matters. Local `language-windows-01`
and `language-share-01`, nine focused tests.
