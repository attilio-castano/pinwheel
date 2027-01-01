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
