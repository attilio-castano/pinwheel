# Let the meter require both answers

[A single OR group](collective-rectangles.md)
can use the early contact A while all speakers
leave B silent. That wastes a contact. Let
some listeners speak early, others late. Both
votes are non-destructive with full renewal
and no drop. Ask the meter for **both**.
A can be certain of a listener in one set
and B of a listener in another without
anyone knowing the identities. The two
witnesses must be different ports.

## A cost prediction

Keep the same two rows, the same binary inner
product P on b-bit labels, the same number m
of export slots and the same parity policy.
Trade public contacts within each slot.
Count an offer once per scheduled port and
slot, whether it speaks on A or B. Charge
the control and the encoding as well.

* With one slot, any dual schedule expands
  by pairs to a positive OR of ab rectangles
  if its banks have a and b speakers.
  This suggests a lower bound near twice the
  square root of the number of labels.
* Try splitting the b coordinates into two
  blocks and testing whether their parities
  differ. A asks whether either
  block parity is one, B whether either is
  zero. Expand both sides using a speaker
  for each possible nonzero first block word,
  and include zero for the complementary
  query. The same code positions should work
  for both tests. At eight bits predict 62
  listeners in place of 255. Count the OR
  contacts explicitly.
* For m slots use 2m blocks. Look for a bound
  independent of how programmers overlap
  rectangles or share listeners. Distinguish
  simultaneous hardware, programmed offers,
  row width and drain. Ask which resource
  changes the exponent. Test what this says
  about adding just one more opportunity to
  combine two sets.

## Scope

Start at `a833d500`. Use the existing duplex
semantics and one Lean thread. Reuse the
[rectangle limits](collective-rectangles.md#plan-and-limits)
and fresh `coincidence-*` attempts. Try
independent small inputs and the full
eight-bit table at the expression level,
then a separate raw replay and budget for
the connected check. Retain the single OR
comparison. Keep the physical candidate
and layout fixed.

## A spare contact pays for every supplier's rank

Here is a use of B even if only the A listeners
have questions. Sort k rounds and let the
surviving listeners offer on A. During every
such slot instruct **all providers to offer B**.
Every live provider pays one more relay hit and
keeps one more unused detector credit. A retired
or disabled provider pays neither.

[Coincidence.balanced](../../Pinwheel/Collective/CoincidenceBalance.lean)
holds for any nonempty prefix. D′ is zero at
exactly the same ports as before. R′+D′−N
is invariant as a signed integer. The ordinary
local rank therefore remains intact, including
prefix-specific rank and clipping. This loses
the guarantee of preserving both individual
fees supplied by the
[interposed cover pulse](collective-checkpoints.md#a-real-ambiguity).

The new public information has a precise meaning.
[The late vote](../../Pinwheel/Collective/CoincidenceOverflow.lean)
is high exactly when **another distinct supply
is available beyond the top k**. With IDs on
otherwise tied units this means at least one
unit in reserve. Without IDs, identical keys
still retire together. The program can

* [ignore the late response](../../Pinwheel/Collective/CoincidenceSpare.lean)
  and pay for the same groups of early approvals,
  or
* [require both](../../Pinwheel/Collective/CoincidenceReserve.lean).
  Without a reserve none of the approvals count.
  Otherwise the approved groups count as before.

This works with arbitrary checkpoint requirements.
It does not assert that the remaining unit meets
a further requirement of its own. With just one
listener and one policy bit, for example, reject
a dispatch unless the first two vehicles meet the
requested grades in order **and** a third vehicle
can stay behind. A change to the availability
of a worse vehicle can change this decision without
changing the winning sequence.

The [poll operation](../../Pinwheel/Collective/CoincidencePoll.lean)
preserves the set of live speakers. The
[two private balances](../../Pinwheel/Collective/CoincidenceFees.lean),
[mask address](../../Pinwheel/Collective/CoincidenceMask.lean)
and [sampled contact result](../../Pinwheel/Collective/CoincidenceBoard.lean)
hold for arbitrary fixed poll lists, including
blank and single-sided readouts. Builds
`coincidence-proof-01..08`. Next check the
local collision example under this remedy, both
with and without a reserve requirement. Check
arbitrary subsets and both tie conventions.
Compare both remedies on the same small raw
programs under the limits above.

## The second contact changes the exponent

Call the bank sizes in each slot a[j], b[j].
Write T for the total of both sizes across
all m slots. Each bank is an OR of arbitrary
rectangles. Each slot asks for both banks.
The answer is the parity of those m bits.
Suppose this computes binary inner product
on all pairs of independent n-bit labels.
In [Lean](../../Pinwheel/Collective/CoincidenceTime.lean)
we obtain, for positive m,

    T ≥ n
    (4m)^(2m) 2^n ≤ (4m+5T)^(2m)
    T ≥ (4m/5)(2^(n/(2m)) − 1).

The last line takes the 2m-th root of the
second. For m = 1 we also have ab ≥ 2^n−1.
At n = 8 this gives at least 32 scheduled
offers. In one OR slot the minimum is 255.
This counts **programmed** offers, including
silent speakers and repeats across slots.

### Proof

Every label needs a distinct
[pattern](../../Pinwheel/Collective/CoincidenceSignatures.lean)
on the left sides of the T rectangles. A
single bit on the right can tell any two
labels apart. For the other inequality take
[all pairs](../../Pinwheel/Collective/CoincidencePairs.lean),
one rectangle from each bank. Intersect the
two left sets and the two right sets. Now one
OR of ab such rectangles has exactly the
required meaning. This gives the one-slot
bound directly.

For m slots use the [product bound](collective-rectangles.md#why-the-product-bound-survives-overlap)
on the expanded groups. We can
[skip](../../Pinwheel/Collective/CoincidenceSkip.lean)
any empty group in the proof. Let w be
3+6ab for nonempty groups and 1 otherwise.
The product of all w is at least 2^n.
Since 4ab ≤ (a+b)²,

    16w ≤ (4+5(a+b))².

[Multiply](../../Pinwheel/Collective/CoincidenceWeight.lean)
and apply the arithmetic and geometric
mean inequality to all m terms 4+5(a+b).
This accounts for the change from m to
**2m** in the denominator of the exponent.

[Integer comparison](../../Pinwheel/Collective/CoincidenceSix.lean)
also shows that for M = 2m, n = kM+p,
1 ≤ k and 0 ≤ p ≤ M,

    2(M+p) 2^k − M ≤ 6T.

For k ≤ 2 use T ≥ n. Otherwise, with
X = 2^k, q = M−p and F = 7q+5p, the
[earlier interpolation](../../Pinwheel/Collective/RectangleRatio.lean)
gives 2MX(7M)² ≤ (2M+5T)F².
Failure of the claim with X ≥ 8 would give
48(2M+5T) < X(87M+80p). But
(87M+80p)F² ≤ 96M(7M)² by applying the mean
inequality to 87M+80p, 20F, 20F.
Their sum is 367M. Builds
`coincidence-proof-09..14`.

Next construct that offer count using the two
different questions about each block. Keep
the zero word for the negative group. Pay for
both its position in the encoding and its port.

## A program within six of the optimum

[Build two complementary groups](../../Pinwheel/Collective/CoincidenceOpposite.lean)
for a block of width d. The first, with
2^d−1 rectangles, asks for odd intersection.
The second, with 2^d rectangles, asks for
even intersection. In both, use exact equality
to one of the possible left words and test the
parity of its intersection with the right.
The zero left word needs only an even test.

For adjacent blocks with parities P and Q,
pool both odd groups on A and both even
groups on B. Now both contacts fire exactly
when P and Q differ. [Pair all the blocks](../../Pinwheel/Collective/CoincidenceBlock.lean)
in order and take parity over slots. Each
coordinate contributes once. Widths can
vary, including among pairs.

[Coincidence.withinSix](../../Pinwheel/Collective/CoincidencePlan.lean)
takes M = 2m, n = kM+p as above. Give p
blocks width k+1, the rest k. The payment is
exactly 2(M+p)2^k−M, hence at most six
times that of **any** m-slot program in this
model. The six-factor assertion uses n ≥ 2m.
When there are more slots the ordinary
one-sided plan is also available on this
machine. Counting blank second contacts as
positive would give an incorrect result.

At n = 8 the dual construction costs 62
offers in one slot, 28 in two, 26 in three
or 24 in four. Single-bank offers at the
same slot counts cost 255, 30, 17 or 12
for the block construction. So the second
contact really helps at short horizons.
The general bounds leave the exact minimum
open. Builds `coincidence-proof-15..17`.

### Two contacts all the way to RX

[Identify](../../Pinwheel/Collective/CoincidenceBanks.lean)
the actual lists of rectangles on the two
contacts. A port chooses at most one. The
[receiver theorem](../../Pinwheel/Collective/CoincidenceReceiver.lean)
works with any two winning labels and codes
for them, given the two checkpoint programs
and a dedicated set of questioners. The
address is the length of the prefix plus
the number of slots with both groups true.

[Assign](../../Pinwheel/Collective/CoincidenceWiring.lean)
the two sets of listeners for slot j to
addresses 2j and 2j+1. Reuse the
[same two publishing ports](../../Pinwheel/Collective/RectangleBroadcast.lean)
and their independent label choices.
[Decode](../../Pinwheel/Collective/CoincidenceInstall.lean)
the resulting groups. This recovers any
list of pairs of rectangle lists, including
duplicates and empty groups. Then
[Coincidence.universal](../../Pinwheel/Collective/CoincidenceBroadcast.lean)
gives the parity sample for any two n-bit
inputs under the digital connection and
timing contract. The universal installation
takes T+3 port groups, 3(T+3)+6 devices,
1+2(2^n+3)+m slots and a clearing slot
before drain. There is no circuit with ab
ports in this construction. The expansion
is a mathematical device in the proof.
Builds `coincidence-proof-18..23`,
`rectangle-proof-39`.

Next price the **width** when both banks see
the same published word. Compare the two
copies of the block code with the shared
one, including the stop and priority bits.
Try mixing a single OR with dual slots under
the same parity table. Determine which to
use at each horizon. Keep the same budgets.

### The price of columns

Use the same physical input alphabet for
the two banks of each slot and across slots.
Let w be its number of selectable left columns,
excluding the last one and any fixed priority
prefix. A left predicate should be a union
of those w columns or always true. A pair of
banks therefore shares at most w singletons
and w(w−1)/2 unordered pairs of **different**
columns. Try proving, with no bound on ports,

    2^n−1 ≤ w(w+1)/2                       for one slot
    2^n ≤ (3 + 6(1+w(w+1)/2))^m           for m slots.

The first bound uses a zero entry in every
column of the target. If a fixed column pair
appears in both orders its right-hand predicate
can take their union. At n = 8 the first
inequality would require w ≥ 23. Check the
construction with w = 32 at the same level
of generality. Use the existing proof limits.

The bounds hold. [Collect](../../Pinwheel/Collective/CoincidenceColumns.lean)
the single columns and their distinct unordered
pairs, then [expand](../../Pinwheel/Collective/CoincidenceShared.lean)
two unions by distributivity. An accepted cell
has a witness in that basis. Constant true also
suffices when both left predicates are universal.
For one slot this last witness can be discarded.
A whole column of ones cannot occur in inner
product. [Compression](../../Pinwheel/Collective/CoincidenceWidth.lean)
now gives both inequalities, against **any**
choice of right predicates or number of
ports. Local builds `coincidence-proof-24..26`.

The w ≥ 23 bound for one slot at eight bits
is on the information columns. With the fixed
prefix and stop, d ≥ 25 and at least 54 slots
before clearing. Compare 72 from a shared
code and 518 for one contact alone. This
leaves a real gap. Check the price and
validity of the shared code in Lean without
enumerating the label space for the proof.

### A shared alphabet from the blocks to RX

Use a column for each possible value of each
block. Test a specific left word by taking its
column. On the right take a union of all columns
of that block with the required parity, including
zero when testing for even. This one alphabet
[supports every question](../../Pinwheel/Collective/CoincidenceBlocks.lean)
in both banks. [Compute the tests](../../Pinwheel/Collective/CoincidenceCompile.lean)
by including columns contained in the target
set. The proof uses the fact that every accepted
word has a witness column. The [connection](../../Pinwheel/Collective/CoincidenceCompact.lean)
only requires this for the ports actually wired.

[Coincidence.launch and launchSize](../../Pinwheel/Collective/CoincidenceLaunch.lean)
now cover the whole construction, from block
widths, addresses and local programs to the
physical sample conditional on the same
premises as `Coincidence.physical`. For
n = k(2m)+p, 0 ≤ p ≤ 2m:

    w = (2m+p)2^k
    T = 2w−2m
    devices = 3(T+3)+6
    slots before clearing = 1+2(w+3)+m.

The factor of two on w in the slot cost
comes from comparing two rows of equal
width. There is no extra slot
for a cover vote on its own. The timing proof
takes the address of every active group into
account. Actual bit-field lengths remain a
separate obligation. Local builds
`rectangle-proof-40`, `coincidence-proof-27..33`.

Can a better prefix code alone reduce w while
keeping **these** questions? Every possible
value on every block must be detectable. A
column shared among two such tests can occur
only where both hold. Try choosing one word
for each question such that no two of these
witnesses can use the same column. Choose
the other blocks' first bits by the order of
the blocks. Count repeated values, not just
nonzero ones. Check for any list of positive
block sizes before asking whether a different
allocation of the bank queries could do
better. Use the same limits.

## The code is optimal for these questions

Fix the **requests** of the paired construction.
Keep every block length positive. Re-encode
the left inputs any way you want, change the
checkpoint programs, reuse columns across
blocks. The least possible w is still the sum
of 2^d over block widths d. In particular
w = 32 for two blocks of four. Closing the gap
between 23 and 32 requires a different family
of queries or a different readout contract.

Here is a small fooling set. A [token](../../Pinwheel/Collective/CoincidenceToken.lean)
is one block position and one of its values.
This equality question occurs on the left
of a negative-bank listener, even for the
zero value. Choose a [witness input](../../Pinwheel/Collective/CoincidenceWitness.lean)
by putting the target word in that block.
Copy the first bit of the word into all
positions **after** it. Fill all positions
**before** it with the opposite bit.

The question is nonconstant. On this input it
needs a high column that implies the question.
If two tokens could use the same column, each
would have to accept both inputs. Two different
values for the same block can't do this. And
if one block precedes the other, the two first
bits would have to agree in one direction and
disagree in the other. [This contradiction](../../Pinwheel/Collective/CoincidenceDiagonal.lean)
requires **one distinct column per token**.
It holds for any collection of disjoint
positive-width blocks.

[Coincidence.optimalLetters](../../Pinwheel/Collective/CoincidenceBasis.lean)
proves the count for arbitrary positive block
lists. [Coincidence.leastColumns](../../Pinwheel/Collective/CoincidenceNecessary.lean)
infers the full test set from the actual bank
program, strips the fixed priority bit and
reserves the last comparison. It matches the
width in `launchSize` without assuming that
the replacement alphabet is one-hot or
a function of each block separately. Builds
`coincidence-proof-34..38`.

[The next comparison](collective-axes.md)
keeps the early vote and replaces the separate
zero questions in the late bank. This is
outside the fixed-query theorem.
