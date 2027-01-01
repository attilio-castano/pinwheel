# How much can the right to wait buy?

Start at `6bce91ab` from the
[invitation problem](collective-opportunities.md#how-short-can-the-invitation-be).
Keep the same proof and trial limits. Use one
proof thread, fresh `stars-proof-*` attempts,
no new chip. The associated executable trials
use the `opportunity-*` limits. Before looking
at the results, try to prove which invitations
are optimal for any widths and how to choose
the widths. The goal is to address every
participant, including support for each
singleton. No requirement to represent all
subsets.

## Why should waiting help?

In five rows of three choices each, a
participant that always needs a witness can
get one of 243 different names. Give each
the right to wait at **exactly one** row.
There are five choices of when, and 81
choices of what to check elsewhere, for 405
possible names. A publisher can omit a row
from a name by offering nothing in that
row. A listener can have several acceptable
letters. It may have a different number of
requirements from everyone else. Is 405
still the limit?

In the product of stars order a zero below
each of the u distinct letters of a row.
Count rank by the number of letters that
are present. The natural capacity formula
is the largest coefficient of

    ∏ (1 + uᵢ X).

See the earlier note on [star products in
Engel's Sperner Theory](https://www.cambridge.org/core/books/abs/sperner-theory/macaulay-posets/58D60B61C4CF0C633C56FF35BAB8D0EC).
Try an independent proof with exact natural
counts. Use the fraction of each rank covered
by all names so far. Show that the fraction
can only increase on going up one step. Then
charge the new names coming in at that step.
This would also tell us when adjoining more
requirements stops helping.

At fixed row count and number of slots,
balancing two widths seems to increase every
coefficient weakly. Try to prove the exchange
and get a finite optimal compiler. For many
slots, compare the bases of exponential
growth with and without compulsory checks.
Check both upper and lower bounds. Include
the constant cost of stopping and retiring
each row, even if nobody is listening.

## Can we price each rank separately?

The maximum number of names is only one
objective. Rank k means k private requirements
per participant. Try assigning each name at
rank k an arbitrary nonnegative integer value
v(k). The stronger prediction is

    ∑ v(rank of name) ≤ maxₖ v(k)·number(k)

for every list of names that can be isolated,
where number(k) counts signatures of rank k.
A full layer would then also solve the weighted
problem. This is a direct form of the Lubell
inequality. It would allow testing the price
of sparse checks, requiring no fractions in
the kernel. Check where it applies if a
participant can supply several different
witness letters. Keep the same limits.

## The weighted bound holds

For positive widths the [kernel proof](../../Pinwheel/Collective/StarsSperner.lean)
works even if the largest weights and the
largest layers occur in different places.
`chosen_optimum` bounds the value by the
value of one specific full layer.
`layer_exact`, `distinct` and `mem_layer`
make that layer a valid antichain.
`sperner` is the unit-price case.

Here is the key counting step. Suppose the
tail has z, x, y signatures on three
consecutive levels. Split a set on the
middle level of the extended order into
p names that wait on the new row and r that
check. Count q and s respectively on the
next level in any set containing everything
strictly above. Induction gives

    p y ≤ q x      r x ≤ s z.

There are u ways to fill an empty position,
so u p ≤ s. The tail satisfies z y ≤ x².
Write s = u p + a. This pays for the
crossing terms, giving

    (p+r)(y+u x) ≤ (q+s)(x+u z).

See [merge](../../Pinwheel/Collective/StarsFraction.lean)
and [fraction](../../Pinwheel/Collective/StarsMass.lean).
It follows that the fraction occupied by
the upward closure increases by at least
the fraction newly enrolled at each step.
An antichain ensures no new name was
already covered. Charge the new enrollment
at the best layer price, clear the
denominators, and the claim follows.

Attempts `stars-proof-01..07` built.
Direct axiom checks on `chosen_optimum`,
`sperner` and `majorize` give propext,
Classical.choice and Quot.sound. This
result so far concerns signatures. The
next step is to prove what it buys for
arbitrary positive mask tests.

## A singleton leaves an antichain witness

Take n fixed local masks per gate, allowing
each listener to skip any subset of gates.
Supply one publication per gate for each
singleton. An all-high row, an empty mask,
several high bits in both operands and unequal
numbers of skipped rows are all legal here.
The masks are independent of the desired
singleton. Enable everyone for the comparison.

For vehicle i, on its own successful call,
record one shared high in every checked row.
Use zero whenever it ignores a row. If the
record for i is below the record for j, the
publication intended only for j also activates
i. Thus i = j. Every witness choice works.
The rank counts exactly the number of non-idle
tests, regardless of which high was chosen.
A zero-width row has every listener idle or
some listener can never pass. It can be
removed without changing the result.

See [Cert.deliver](../../Pinwheel/Collective/StarsTests.lean),
[Isolates.signatures, price and limit](../../Pinwheel/Collective/StarsFees.lean).
For the reverse direction, [code](../../Pinwheel/Collective/StarsCode.lean)
uses at most one high for each publication,
one-hot requirements and idle for each zero.
Hearing a publication is precisely inclusion.
Take any n names from one layer. They work.
[exact_capacity and value_of_layer](../../Pinwheel/Collective/StarsCapacity.lean)
give the if and only if and attain the weighted
bound. Vehicle identities, enabled bits and
the channels are fixed. Changing those as
part of the publication can exceed this bound.

Attempts `stars-proof-08..12` built.
Direct axiom checks on both capacity
theorems, `Isolates.price` and
`Isolates.stripped` used at most the
three foundation axioms.

[StarsGates](../../Pinwheel/Collective/StarsGates.lean)
makes the successful announcements directly into
`Dispatch.Gate` programs. `exactly` identifies
the selected pool with `sole` on every call.
`price_call` counts every stop and retirement.
Build `stars-proof-13`. The spare letter in the
queue example leads to [voluntary group
calls](collective-subscriptions.md).

## The schedule is forced at 400

[invitation](../../Pinwheel/Collective/StarsOptimum.lean)
gives the exact capacity for **any slot
budget**, with and without permission to
wait. To maximize the number of addresses
at budget s, try every row count r from
zero to ⌊s/3⌋. For r positive divide s−2r
into r widths as evenly as possible. Use the
best layer for optional checks and layer r
for compulsory checks. Pick the first row
count maximizing that number. The empty
list supports a single address.

To see why this search suffices, let P be
the generating polynomial of the remaining
rows. Replace two widths a+2 and b by a+1
and b+1, with a ≥ b. The new polynomial
minus the old one is

    (a+1−b) X² P(X).

All coefficients improve weakly. The sum of
squares strictly decreases, so this gives
[termination](../../Pinwheel/Collective/StarsEqualize.lean).
The [balanced shape](../../Pinwheel/Collective/StarsEven.lean)
is then determined up to order. Extra
letters can always be spent in a nonempty
schedule. Zero-width gates can be removed
before comparing with the optimum.

| Slots | Optional | Compulsory |
|---|---:|---:|
| 24 | 297 | 256 |
| 25 | 405 | 320 |
| 26 | 513 | 400 |

All six values agree in the independent
integer-partition check. [StarsFleet](../../Pinwheel/Collective/StarsFleet.lean)
checks the four values needed at population
400 in the kernel. [force_schedule](../../Pinwheel/Collective/StarsForced.lean)
shows that **every** schedule with room for
379 or more users under the 25-slot budget
has precisely five rows of width three.
Any different row count gives at most 378.
Given one non-three width, balance the four
remaining rows. Even this relaxation gives
at most 378. A row with no letters would
leave too few slots for the rest.

This also determines the cost of private
[subscriptions](collective-subscriptions.md).
Call a participant flexible if at least one
of its tests admits two different letters.
For n ≥ 379 and at most 25 slots, the exact
criterion for n single calls with at least
c flexible participants is

    8n + c ≤ 3240.

See [tradeoff and exact_fleet](../../Pinwheel/Collective/StarsTight.lean).
Thus the forty at n = 400 survive comparison
with **all** width choices and all wait
patterns in this language. No restriction
on the number of high bits a publisher may
send in any of the single calls.

Builds `stars-proof-14..22`.
Direct axiom checks on `canonical`, `optimal`,
`invitation`, `optional_min`, `mandatory_min`,
`force_schedule`, `tradeoff` and `exact_fleet`
give propext, Classical.choice and Quot.sound.

Can the remaining populations from
361 through 378 gain anything from the
next-best width distribution? See the
[unequal-width test](collective-volunteers.md).
