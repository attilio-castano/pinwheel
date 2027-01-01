# Can an unused address become a group call?

Use the [dispatch](collective-opportunities.md)
with one fixed subscription bit per willing
participant. They can answer their own calls
**even when they decline the group call**.
A global disable would lose this ability.
The dispatcher can address one participant
or summon the volunteers without learning
or compiling their consent bits. In particular
it can immediately run the queue among the
volunteers. No extra transfer of the winning
list. One paid row still means one silence to
the local clock.

Try this on the [five rows of three](collective-invitations.md)
where the 400 participants leave just five
of 405 possible addresses unused. What is
one unused name worth? Allow one bit added
to an existing mask for a voluntary second
purpose. Require the same singleton calls to
work regardless of all these choices. Load
every participant and leave waiting roles
unchanged. Exclude a private change to a
score, the enable bit or the instructions.

## The idea

Suppose the ordinary names have four letters
and wait once. An unused name can be reached
from eight peers with the same wait, by
changing one of four letters into one of
two alternatives. Each peer can keep its
primary test and accept one more high in
that row. It will then respond to that spare
name as well as its own.

* Five holes, one on each choice of waiting
  row. Use letter 1 in all other positions.
  Publish five 1s to invite **forty**
  independent volunteers, leaving all four
  hundred singleton calls intact.
* To give everyone their own volunteer option
  for a particular group, partition each set
  of 81 names into nine groups of nine. Keep
  a center and give its eight neighbors the
  choice. This is the usual ternary perfect
  code of length four. See the construction
  and Theorem 4.1.1 in
  [Hall's notes](https://users.math.msu.edu/users/halljo/classes/codenotes/hamming.pdf#page=4).
  Here noise correction plays no role. Calling
  a center addresses a different set of
  opt-ins from calling a neighbor. This would
  provide **360** singleton names and 45 groups
  with eight private choices each.

Predict an exact tradeoff of **8n + c ≤ 3240**
for n singletons, c participants able to add
one useful letter. Up to c = n, expect equality
whenever c is a multiple of eight. Try arbitrary
wait patterns and arbitrary initial masks, even
where several participants share the same extra
letter. A useful letter has to be absent from
its own site's mask, at an existing test.
It is enough for the upper bound that the extra
letter preserve all singleton calls.

## Why it might be true

Take a uniformly random maximal chain of names,
adding one letter at each step. At rank four,
also consider the neighboring name obtained by
changing the **last added** letter. The chain
can visit at most one enrolled signature. If
the neighbor is enrolled and its extra letter
is the one just added, the chain can visit none.
An earlier member would also receive the
neighbor's call, while a later member's call
would be heard by this neighbor with that
extra bit. This suggests a charge of 1/405 per
enrollment at rank four plus another 1/(8·405)
per added letter there. A participant at any
other rank should already cost more than both
of those charges. Try to prove it by counting
upward shadows and marked edges, avoiding
probabilities and factorials.

What if every participant must choose on
**the same** group call? One grant on one-hot
initial tests can repair precisely one mismatch.
Split ordinary addresses by the row and letter
at that mismatch. Other checked letters must
fall within the published sets. Each part
faces a smaller star product. Determine the
capacity, check the construction, and look for
a way to break that restriction with arbitrary
initial masks.

## Decision and limits

Initial decision at `45ed8116`. Retain the
[invitation limits](collective-invitations.md)
and use fresh `subscription-*` names.
Prove uniform bounds and the link to gates
where possible. Use at most 1.8 million live
cases, 50 million transitions or raw port ticks
and 20 CPU minutes per finite partition. Test
all 400 ordinary calls and all centers against
all allowed local two-state responses. Try the
aggregate call with different opt-ins. Include
a positive case where the same singleton still
works and a deliberate failure where two
addresses overlap. Compare the closed form
with all width-three publications. Require
private inputs, contact widths and costs in
each experiment. Decide any connected runs
separately. No new chip changes.

## Why the rank-four bound survives arbitrary waits

At the level of names the tradeoff holds.
See [Safe.five](../../Pinwheel/Collective/SubscriptionTrade.lean).
A volunteer x has an alternate signature h
changing a single positive coordinate to
another positive letter. No enrolled signature
can contain h. Different volunteers can share
the very same alternate.

Count **ordered pairs** of adjacent rank-four
names. There are 405·8 such pairs. Focus on
those whose first name contains an enrolled
signature or one of its alternates. The
[counting argument](../../Pinwheel/Collective/SubscriptionBudget.lean)
uses three disjoint sets of pairs.

1. A rank-four enrollment uses all eight
   pairs starting there.
2. Its subscription uses the extra pair
   (h,x). Only x is enrolled.
3. Every rank-three name above or equal to
   an enrollment uses twelve pairs. Fill
   one of its two unfilled positions in
   two different ways, giving 2·3·2 choices.
   Both endpoints already contain an
   enrollment below rank four. Neither
   can be enrolled. The original rank-three
   name is recovered by erasing the differing
   position, so there is no double counting.

Below this step the ordinary fraction argument
applies. Twelve times 270, the number on rank
three, gives exactly 3,240. Above it use the
fraction argument again, keeping **both**
ordinary and alternate names in the upward
closure. Every rank besides four has room for
a price of nine per enrollment, including
any possible extra bit. Even an unusually
expensive set of short or long names cannot
evade the count.

[Safe.priced](../../Pinwheel/Collective/SubscriptionCharge.lean)
and `Safe.trade` give the parametric version.
For r rows of u letters, use rank k ≥ 1 with
d = k(u−1) and sizes W. Check the rank price
inequalities (d+1) Wⱼ ≤ d Wₖ away from k and
d Wₖ ≤ (r−k+1) u (u−1) Wₖ₋₁. Then

    d n + c ≤ d Wₖ.

This is a statement about incomparable
primary names and one usable extra neighbor
per volunteer. It does not require identical
ranks or distinct alternates. The connection
to arbitrary masks is a separate step.

Local builds `subscription-proof-01..09`.
Direct axiom checks of `Safe.budget`,
`Safe.priced`, `Safe.trade` and `Safe.five`
give propext, Classical.choice and Quot.sound.

## When combining optimal parts fails

`subscription-unit-01` at `d3b3651e` failed.
We tried optimizing each mismatch position
independently. For widths (1,2,3) and a common
call with (0,1,2) highs per row, the resulting
third listener also heard the **first** private
call. See `subscription-conflict-01`.

| Primary | Activated by opting in |
|---|---|
| (0,2,1) | (0,1,1) |
| (0,2,2) | (0,1,2) |
| (0,0,3) | (0,0,1) |

Each primary has one mismatch. The spare part
of the third row is below the first primary.
A common rank prevents this problem. Call it
a lower bound. The independent optimization
still gives an upper bound because the members
within each part form an antichain. For this
example take (0,1,3) as the last primary with
(0,1,1) as its alternate. Sharing an alternate
is fine.

`subscription-fix-01` predicts two gaps
between these bounds on five rows of three.
Try to close the overall maximum by comparing
the two bounds at every shape. Keep the failed
example as a regression. Rerun the corrected
unit tests under a fresh name, then the original
finite studies.

## A spare name has eight uses

At clean `ef93076d`,
[the corrected compiler](../../scripts/collective/subscriptions.py)
passed seven tests under `subscription-unit-02`.
The remaining attempts use
`PYTHONPATH=scripts python3.12 -B -m collective.subscription_trials MODE`.
Retain the original failure log.

* `subscription-packing-01` checked 45 disjoint
  groups covering all 405 names. Removing any
  first g centers and arming their neighbors
  gives n = 405−g, c = 8g. For g = 0,5,45 it
  tried all 1,165 singleton calls, every
  reserved call and both local responses
  of each volunteer. With inputs fixed at the
  publisher each response depends only on
  its own bit, so the two extremes cover
  every combination. The check budgeted
  4,718,250 row tests for those calls. In
  the deliberate overlap, reissuing a center
  as a primary summons nine instead of one.
* `subscription-pulse-limit-01` (`pulse_limit`)
  compared 1,024 vectors of numbers of highs,
  sufficient up to permutation of the three
  bits in each row. With only one initial
  letter per requirement the best single
  common volunteer call across rosters has
  **216** positions. Both bounds agree there.
  A common rank attains it at 35 publication
  shapes, the permutations of (1,1,3,3,3),
  (1,2,3,3,3) and (1,3,3,3,3). Tested all
  216 calls in both configurations at the
  first shape. The two unresolved intervals
  are 15–16 for (0,0,1,2,3) and 116–119 for
  (1,1,2,2,2). This maximum does not apply
  if other masks already have multiple bits.
* `subscription-pulses-01` ran four entire
  dispatches in the raw guard model, at
  10,956,096 port ticks. Use the 400 names,
  five centers and forty possible opt-ins.
  Editing only the private bit at site 1
  position 111 changes **all eight** group
  awards. The first seven go to 1,2,5,8,17,26,53
  and the last is vacant. Now use 0 and move
  the seven down the queue. RX changes from
  zero at 3,775 to one at 3,779. Nine exit
  decisions change and 48 date pairs change.
  Repeat the same consent edit on the direct
  call to vehicle 0. Both times that vehicle
  takes job zero. Every public vote, assignment
  and date pair stays fixed. The two runs test
  independence from a private decision that
  is critical to a different public question.

These are finite and raw checks, distinct
from both the counting theorem and the
[initial connected example](collective-opportunities.md#a-400-vehicle-assignment-through-the-connected-source).

## Forty is exact even with arbitrary masks

[flex_price and forty](../../Pinwheel/Collective/SubscriptionFlex.lean)
bound the number of listeners having a test
with at least two accepted letters anywhere
in their local program. The sole premise about
the resulting calls is that every participant
can be addressed individually. Publications
can contain arbitrary sets and the waits can
differ. Choose one witness for every call.
Replace a witness by another acceptable
letter at one test. The resulting name cannot
lie below **any** enrolled name, since that
would cause the listener to answer a second
singleton. This is exactly the hypothesis
needed to use the tradeoff. Even an unused
option incurs this price.

As a consequence, if supplementary bits can
all be on at once, there can be at most 40
such listeners at population 400. The first
five omitted centers attain this bound with
a single collective call. This uses the same
25-slot clock schedule. Changing a requirement
into a wait, a bid, or a conditional action
is outside the bit-addition model.

Builds `subscription-proof-10..12`. Direct
checks of `flex_price` and `forty` require
only propext, Classical.choice and Quot.sound.

## Programming two ways to hear

[Book.two](../../Pinwheel/Collective/SubscriptionConsent.lean)
provides the other direction for one letter
per ordinary requirement. Every home has
a backup which is either itself or differs by
one positive letter. The local test, when
armed, takes a high at either of the two letters.
This gives a disjunction of **whole names**
on a publication of at most one high per row.
In general taking unions row by row would
also admit combinations mixing many changed
letters from different names.

Use `form` with distinct home names of the
same rank and no other home equal to a
backup. `Book.dial_one` preserves all the
singleton calls under every independent
consent assignment. Call any y containing
no enrolled name. `Book.dial_group` admits
precisely the willing participants whose
backup fits inside y. `Book.option` identifies
the exact masks counted by the upper bound.
The same invitation price applies. Builds
`subscription-proof-13..15`. The four direct
axiom checks report at most the standard three.

## Attaining every point

The [three-letter construction](../../Pinwheel/Collective/SubscriptionTernary.lean)
takes the four symbols with checks 0111
and 1012, adds one to distinguish a letter
from a wait, then inserts a wait at each
of five positions. The kernel checks that
the 45 centers lie on layer four. Centers
differ in their wait or differ on at least
three letters. Reserve the first g, with
0 ≤ g ≤ 45.

The following are proved in Lean.

* [curve](../../Pinwheel/Collective/SubscriptionFrontier.lean)
  constructs 405−g participants. Every
  private call still works under **every**
  vector of consent bits. Turning them on
  makes 8g participants flexible. This
  saturates the bound at every integer
  population from 360 to 405.
* [eight](../../Pinwheel/Collective/SubscriptionAudience.lean)
  counts the people associated to each
  reserved call. [live](../../Pinwheel/Collective/SubscriptionPage.lean)
  covers the 400-person pulse. The only
  rank-four names below five 1s are the
  first five centers. Thus the pulse
  reaches every armed neighbor of those
  centers at once, with no ordinary hit.
* [selected, selected_group and
  selected_aggregate](../../Pinwheel/Collective/SubscriptionSelect.lean)
  identify all three pools for the actual
  dispatch gates. Private calls, a reserved
  address and the collective call all take
  25 slots. The served cars can now use the
  [existing job compiler](collective-opportunities.md).
  In particular subscribers can compete after
  spending their permissions without the
  publishers knowing their consent.

Local builds `subscription-proof-16..23`.
Direct axiom checks on these results, `full`
and `cost_group` use at most the standard
three. The Python code orders names by
support first. Lean numbers the layer in
recursive order. The Python masks encode
letter 1 in the low bit, sent last. The
Lean invitation proof puts letter 1 first.
These are permutations preserving who
hears each publication. Such permutations
can change private timing and tie breaks.
The four raw cases above use the Python
order throughout. They do not certify
identical generated fields across those
two enumerations.
