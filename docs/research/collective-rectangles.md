# Pricing the readout of two winning labels

[Checkpoint listeners](collective-checkpoints.md)
can stay eligible exactly when each successive
label is acceptable. That makes them physical
candidates for evaluating a table of a pair
of winners. How much **time** can replace
**wiring and state** in this particular protocol?

## Comparison

Force a first and second independent label x,y.
Use a high prefix to distinguish their ranks.
Initially give each label a private position
among n columns and reserve a stop position.
Charge for that width. A checkpoint on the two
rows computes the rectangle A × B, with arbitrary
subsets A and B. No local record of a winner.
Allow any label code in lower bounds. Assume
all n² pairs are possible. With sorted inputs
drawing from the same range that needs proof.

After two rows, have the surviving listeners
make **non-destructive** offers on A in static
groups, one group per slot. No B. Each group
yields the OR of its rectangles. All other
ports are silent. Measure the parity of those
groups using one meter table. Thus we compare:

* One OR slot, possibly many simultaneous
  listeners, positive polarity.
* One listener per slot with parity readout.
* Intermediate fixed groups. Count each
  programmed offer separately if a listener
  occurs in several groups. Also count the
  actual devices. One preloaded question per
  listener. Keep blank slots in the price.

This is a restricted experiment. The known
host can compute a two-label function directly.
There is no claim this is the best way to do so.
The electrical question is whether one collective
can **consume** the surviving states of another
in the same installation. Try compact codes,
more than one contender for each rank, and an
example where the choice of winners matters.

### Predictions

Take n = 2^b, b positive. Let I be inequality
of the two labels and P be the parity of their
coordinatewise AND. For ordinary positive OR
and plain XOR of rectangles, try to prove:

| Table | All speakers together | One per parity slot |
| --- | ---: | ---: |
| I | first r with choose(r, floor(r/2)) ≥ n | n |
| P | n−1 | b |

At 256 labels, these predict 11 versus 256
and 255 versus 8. A previous estimate of 255
for the inequality parity column would allow
a free input-dependent offset. That changes the
interface. Keep eligibility, an individual
relay's charge and a parity of public offers
distinct.

The OR count is Boolean rank, as in
[Haviv and Parnas](https://arxiv.org/pdf/2203.13073#page=2).
A parity of rectangles instead uses rank over
the two-element field. For the inequality OR
bound try the [antichain result](collective-handoff.md).
For P in the OR column, no all-one rectangle
should cover more than n/2 pairs, with each
nonzero row attaining it. Derive that inequality
and a bound for mixed groups using the orthogonal
sign matrix H(x,y) = (−1)^P. For context see
[the discrepancy method](https://theoryofcomputing.org/articles/v018a019/v018a019.pdf#page=2).

### A possible interpolation

Fix m between 1 and b. Split b coordinates
as evenly as possible into m blocks. Use
one OR per block for its own P, then parity.
Predict a total of about m(2^(b/m)−1) offers.
Could clever overlapping rectangles or reused
listeners do much better?

Try a signed expansion. If z_j is the number of
votes in group j, multiply the functions
1−2z_j. Their product has the correct sign and
absolute value at least one. In the expansion
every monomial is another rectangle. Use the
Hadamard discrepancy bound on each, then a
weighted Cauchy inequality. Compare the sum of
absolute monomial values with the absolute
value of the original product at each pair.
Test a universal constant-factor bound. Record
which resource the proof prices.

## Plan and limits

Start at `81137232` with the proof budget of
[checkpoints](collective-checkpoints.md#scope).
Use the established Lean modules for the slot
semantics, antichains and rank. Develop missing
finite arguments without changing dependencies.
Use `rectangle-*` attempts after earlier replays.
At most 1.8 million live states per search,
50 million transitions per partition, 20
minutes CPU. Enumerate the small tables and
all inputs for the eight-bit target. Check
slot and raw phases separately within 50
million raw port-ticks per attempt. Set pin
budgets after that. One main run at a time.
No claim of a new combinatorial invariant,
speedup over a host with the values in hand
or physical timing.

## Time can substitute for offers

For any static list of m OR groups compute P
on b-bit labels by taking parity of their m
public bits. Each listener stands for an
arbitrary rectangle of the two labels. A slot
may have no offers. Count each of its r[j]
**programmed** offers even if it will be silent
on this input. Let T be their sum. Then:

    2^b ≤ 3^m ∏ (1+2r[j])
    T ≥ b
    2^b m^m ≤ (3m+6T)^m

This implies T ≥ m(2^(b/m)−3)/6 for m
positive. The stronger of the two lower
bounds depends on the regime. In particular
a fixed number of groups requires exponentially
many offers. The first bound also implies a
bound on physical listeners, since no group
can have more different speakers than the
number installed. A speaker offered in three
groups contributes **three** to T but may be
one physical listener.

For b = km+p with k ≥ 1 and 0 ≤ p ≤ m, put
k+1 coordinates in p groups and k in each
remaining group. In a group of width w, use
one rectangle per nonzero left word. Require
that word on the left and odd intersection
with it on the right. The all-zero word never
needs a positive vote. This gives

    U = (m+p)2^k − m    and    U ≤ 7T.

[Rectangle.withinSeven](../../Pinwheel/Collective/RectanglePlan.lean)
proves correctness, the same number of slots
and this factor against **any** such schedule.
Each constructed offer can have its own
listener. [The compiler](../../Pinwheel/Collective/RectangleBlock.lean)
permits any list of block widths. At b = 8:

| OR slots | Widths | Offers | Larger group size |
| ---: | --- | ---: | ---: |
| 1 | 8 | 255 | 255 |
| 2 | 4, 4 | 30 | 15 |
| 3 | 3, 3, 2 | 17 | 7 |
| 4 | 2 each | 12 | 3 |
| 5 | 2, 2, 2, 1, 1 | 11 | 3 |
| 6 | 2, 2, 1, 1, 1, 1 | 10 | 3 |
| 7 | 2 then six ones | 9 | 3 |
| 8 | 1 each | 8 | 1 |

These prices exclude forming the two labels,
coding and requesting the subsets, installing the
speakers, polling, and reading the final parity.
They concern the fixed public readout alone.
Adaptive groups, private charges and arbitrary
decoders are outside the theorem.

### Why the product bound survives overlap

Use the n by n sign matrix H of P, n = 2^b.
For a rectangle of area A with signed sum C,
[orthogonality](../../Pinwheel/Collective/RectangleWalsh.lean)
and [Cauchy's inequality](../../Pinwheel/Collective/RectangleEnergy.lean)
give C² ≤ n A. Completing a square gives a
[linear inequality](../../Pinwheel/Collective/RectangleBox.lean)
for any integer t:

    2tC ≤ A + t²n.

Write z[j] for the number of competing yes
votes on this input in group j. Multiply H
by all the factors (1−2z[j]). On a correct
schedule every entry in the product is
positive, since each nonempty group reverses
the sign once. Denote its sum by S. Thus
S ≥ n². Expand the product. Each term is
a signed restriction of H to a rectangle,
including possible empty intersections.
Count multiplicity. There are ∏(1+2r[j])
terms. Apply the linear inequality to each,
negating t at a negative term.

The sum W of their areas equals the sum of
the products of (1+2z[j]). At every cell
1+2z ≤ 3 |1−2z| for nonnegative integer z.
Hence W ≤ 3^m S. The summed linear inequality
now reads

    2tS ≤ 3^m S + t²n ∏(1+2r[j]).

Take t = 3^m and cancel. [Rectangle.bound](../../Pinwheel/Collective/RectangleBound.lean)
proves this with [an inductive certificate](../../Pinwheel/Collective/RectanglePrice.lean)
that doesn't materialize the exponential
expansion. Arithmetic and geometric means
give the [total bound](../../Pinwheel/Collective/RectangleTotal.lean).
The participation signatures of distinct
left inputs must differ since a right input
can test any bit. [Rectangle.lengthBound](../../Pinwheel/Collective/RectangleRows.lean)
therefore gives T ≥ b.

### Where seven comes from

When k ≤ 4, U ≤ 7b. Otherwise X = 2^k ≥ 32.
Set q = m−p, F = 7q+5p. Apply arithmetic
and geometric means to q copies of 7 and
p of 5. Since 7² ≤ 2·5², this gives
(7m)^(2m) ≤ 2^p F^(2m). With the total bound
this [implies](../../Pinwheel/Collective/RectangleRatio.lean)

    m X (7m)² ≤ (3m+6T) F².

If U > 7T then 224(3m+6T) < X(207m+192p).
But (207m+192p) F² ≤ 224m(7m)² by the
three-term mean inequality on 207m+192p,
48F and 48F. Their sum is 879m. This gives a
[contradiction](../../Pinwheel/Collective/RectangleSeven.lean).
All inequalities are over integers.
Builds `rectangle-proof-01..16`. The estimate
leaves room for better groupings and constants.

## Exact endpoints for inner product

The single group bound can be sharpened from
a constant-factor comparison to equality.
For an OR of rectangles no rejected input pair
may trigger any rectangle. Each speaker's
entire rectangle is therefore inside the set
of ones.

Write A × B for one such rectangle and
f(x) for the signed sum of H(x,y) over B.
It is −|B| throughout A. Add a fixed member
of A to every x by bitwise XOR. This
[translation](../../Pinwheel/Collective/RectangleShift.lean)
is a permutation and reverses the sign of f.
If B is nonempty the translated copy of A
is disjoint from A. Thus 2|A|·|B|² ≤ ∑ f² =
n·|B| by the same orthogonality as before.
[Each speaker](../../Pinwheel/Collective/RectangleSingle.lean)
can cover at most n/2 accepted pairs. Empty
rectangles satisfy the bound too.

The signed sum of H is n. This leaves
n(n−1)/2 accepted pairs to cover. There must
be at least n−1 speakers, even with arbitrary
subsets. One per nonzero row attains this.
[Rectangle.exactGroup](../../Pinwheel/Collective/RectangleCover.lean)
includes the construction. At the other end
k = 1, m = b, p = 0 in the block construction
give b speakers in b slots. The signature bound
is tight as well. Local builds
`rectangle-proof-17..19`.

## The other exponential gap

For inequality, [Rectangle.iffSize](../../Pinwheel/Collective/RectangleCode.lean)
characterizes every possible length of a single
OR group. Write the membership of each first
label in the left sets as a binary word. If the
word of x is contained in that of y, any witness
for (x,y) gives one for (y,y), impossible.
[These words](../../Pinwheel/Collective/RectangleInequality.lean)
must therefore be incomparable. Conversely give
each label a different word from the middle
layer, and look for a one that became a zero.
One listener tests each position. At 256 labels
the middle layer on ten bits has size 252.
Eleven bits give 462 choices. Eleven speakers
suffice and are necessary.

For a parity of single speakers,
[Rectangle.xorExact](../../Pinwheel/Collective/RectangleRank.lean)
gives one speaker per label as the optimum
for **even** label counts. The XOR of all
columns is the constant one. XOR that with
one of the original columns to obtain a
single-label indicator. Thus the
[span](../../Pinwheel/Collective/RectangleSerial.lean)
of the left membership functions contains
all label indicators. The lower bound follows
from the existing triangular rank lemma.
One speaker per left label, testing that
label against any different right label,
attains it. At 256 labels this is 256 votes
and slots. It is a bound on serial parity
of live membership bits, with no extra
label-dependent contribution. Local builds
`rectangle-proof-20..23`.

## The wire bringing in the labels

Can more speakers buy back the two rows of
comparison time? Fix d positions describing
a label. Every time a particular left label
wins, assume its same d bits reach all listeners.
Permit arbitrary fixed codes on the two sides,
including common extra positions. Keep the
public readout of this study.

Before the first D, a listener can only listen
for some subset of highs. With no D it passes
every label. Try compressing **all** listeners
in a group to one speaker per source position
in a mathematical comparison with unrestricted
rectangles. Keep one constant for unconditional
passes. If that works, any offer bound applies
to the compressed groups as well. In a single
positive slot with a zero in every column,
even the constant should disappear. Include
the final position that is too late to test.
Assess the consequence for skewing the code
or installing more devices. Count the ordering
prefix separately in any upper bound. Use the
proof budget above.

### More listeners cannot shorten a single positive group

Write d for the left code length, including
the stop contact. Take d positive. After a
separate fixed prefix of any length these are
[exactly the available tests](../../Pinwheel/Collective/RectangleFit.lean):

* accept all, or
* accept a union of some of the **first d−1**
  columns of the label code. The empty union
  rejects all.

Use D at the last position to achieve any such
union. A deadline earlier in the row leaves
[even fewer opportunities](../../Pinwheel/Collective/RectangleWidth.lean).
A [fixed prefix](../../Pinwheel/Collective/RectanglePrefix.lean)
cannot improve this. No assumptions about how
the right side was coded are needed for the
following bounds.

[Compress a group](../../Pinwheel/Collective/RectangleCollapse.lean)
to one abstract rectangle per early column.
For column h its right set is the union of
the right sets of **all** speakers whose
left set contains that column. Whenever h is
high, these speakers pass on the left. And
each actual yes has a witness h, provided
we include a constant one for the unconditional
speakers. The compressed right sets need not
be programmable. The lower bounds already
allow arbitrary rectangles.

* For m slots computing inner product, this
  [forces](../../Pinwheel/Collective/RectangleInput.lean)
  b ≤ d−1, since distinct labels must differ
  before the stop, and 2^b ≤ (3+6d)^m by the
  product bound.
* For a single positive slot, if for each
  right label some left label must give zero,
  the constant can be omitted altogether.
  [One slot](../../Pinwheel/Collective/RectangleLatency.lean)
  then forces d ≥ 2^b for inner product and
  choose(d−1, floor((d−1)/2)) ≥ 2^b for
  inequality, even with **unlimited** speakers.

At b = 8 use a one-bit priority prefix and
a final untested position. Inequality needs
just 13 positions with middle-layer tags and
their complements. For inner product use one
position per nonzero word of each block.
A block of value zero contributes all zeros.
On the right select the positions odd against
the desired word. The single-group code uses
257 positions. With eight parity slots this
falls to 10, using the raw bits. Both meet
the corresponding width lower bound with
the prefix. Including load, two retirements
and export, that is **518 versus 31** slots.
This counts the forward path, before drain.
The circuits still need their instructions,
the redundant transmissions and their wiring.
Builds `rectangle-proof-24..29`.

### From two inputs to a received bit

Use [the suffix meter](collective-checkpoints.md#composition-through-the-meter).
Its offset is N, the entire sort length.
The new total is N plus the number of
positive group votes. Put the alternating
table in positions N through N+m. A listener
scheduled in several groups must answer the
same question in each.

[Rectangle.physical](../../Pinwheel/Collective/RectangleReadout.lean)
links the group readout to a sample on the RX
port, conditional on the same connection,
stability and timing obligations as before.
[Panel](../../Pinwheel/Collective/RectanglePanel.lean)
extracts the actual groups and verifies the
parity decoder. [Sides](../../Pinwheel/Collective/RectangleSides.lean)
uses one set of listener instructions per
row. [Roster](../../Pinwheel/Collective/RectangleRoster.lean)
establishes the ordering condition with one
priority bit, even with ties or additional
losers below second place. The listener mask
witnesses must work for all possible labels.
The theorem is per connected execution.
It does not verify any host code.

Builds `rectangle-proof-30..33`. Next try
constructing a canonical installation from
an arbitrary list of lists of rectangles.
Use two publishers and a cover. Put one
listener per occurrence with no sharing.
Count every device. Use the one-hot code
as a universal starting point. Share column
tests later whenever feasible.

### A total construction

[Rectangle.universal](../../Pinwheel/Collective/RectangleUniversal.lean)
takes *any* static schedule of rectangles and
any two b-bit labels. It gives the sampled
answer under the stated hardware contract.
There are no side conditions on the shape
of the rectangles or which labels can win.
Even empty groups and repeated questions
are allowed.

For T occurrences in m groups install T+3
independent port groups. Two publish, one
covers, the rest listen. Each occurrence has
[a different name](../../Pinwheel/Collective/RectanglePorts.lean)
even if ordering the entries a different way
would leave the answer unchanged.
[Grouping](../../Pinwheel/Collective/RectangleInstall.lean)
them at the end recovers the exact original
list. A [pair of publishers](../../Pinwheel/Collective/RectanglePublish.lean)
can select any ordered pair without changing
the list, cover, questions, timings or table.
In the two-rate fixture this is 3(T+3)+6
devices, including a TX, relay and detector
per port, three shared control sources,
the meter, table TX and receiver.

The universal code uses one high per label,
separate priority and stop bits. The number
of slots is 1+2(2^b+3)+m, plus the usual
clearing slot and drain. Use the
[general construction](../../Pinwheel/Collective/RectangleBroadcast.lean)
with other valid codes to reduce this length.
The abstract roster enumerates possible keys
only to specify the result. No controller
does that enumeration. Logical length is
unbounded in this theorem. Actual tapes are
limited by their TX and counter fields.
Local builds `rectangle-proof-34..38`.

## Test of the two-contact compiler

Use one compact **shared** alphabet for each
block on both rows. One position per nonzero
value for ordinary groups, every value for
[coincidence](collective-coincidence.md)
groups. An independently supplied Boolean
table for each side of a rectangle specifies
the desired test. Reject tests that can't
be expressed by OR-ing those positions.
Each port is scheduled exactly once and has
no drive during a comparison. If the test
passes the final relay total minus the load
should be one, zero otherwise. The public
table computes the parity of the count of
qualified groups.

* Test the entire 256 by 256 truth tables in
  parallel across **right labels**, using
  exact bit sets. Include all slot counts
  1..8, single groups, paired groups where
  applicable and their cheapest mixture
  within this family. Count the transitions
  at the level of individual label pairs
  per offer, per group and per coded symbol
  in separate partitions. Check the physical
  positions give exactly the requested masks,
  including zeros. Repeat for inequality.
* At width up to four bits check the actual
  slot sequence for independent publishers.
  Include a losing challenger for second place
  and a changed enable in raw runs. Use two
  fixed programs for inequality on eight bits,
  compare the individual offers and full
  wire time. Charge every extra cover, seal,
  test and poll. Count a raw tick per port
  through the end of drain. Use the same
  50 million limit per comparison partition.
* Set separate budgets for connected replay.
  Prioritize the changing winners and comparing
  the resource curves on the same data. This
  setup uses tables to synthesize listener
  requests. The labels on the wire are public.
  No claim about the best design if a host
  simply reads both, or if a sender may itself
  compute a predicate on both inputs.

The [test generator](../../scripts/collective/rectangle_trials.py)
uses two different middle-layer alphabets
for inequality in one group. The low-priority
publisher sends the complement of its tag,
so the listener can hear a one on each row.
For parity of intersection, the two publishers
share an alphabet. With eight-bit labels, the
62-port construction should use only 34
positions in each row, 72 slots total, and
201 devices. Try x = 165 and y = 51 then 55,
with responses zero and one. Try the same
change by revealing the stronger third
contender via one availability bit. Keep
the 51 contender present, and add a seal.

[Current compiler](../../scripts/collective/rectangles.py)
groups the coordinates into nearly equal
slots. A slot of size at least four uses a
coincidence test on two nearly equal blocks.
Force either strategy for the comparison.
Test seven bits in two slots to exercise
both forms on one packet. The ordering of
block positions is a choice of indexing.
Parity is invariant under simultaneously
permuting coordinates on both sides.

## Eight bits with full tables

At `4199209e`, run
`PYTHONPATH=scripts python3.12 -B -m collective.rectangle_trials NAME`.
Logs in `build/collective/rectangle-NAME-01`.
The `tables` pass compares each installed
listener to its rectangle, and each of 22
programs to its target on all 65,536 inputs.
The largest partition prices 33,883,136
operations. The independent little-endian
row digests distinguish inequality
(`917bcd2d…`) from inner product
(`ef4c5cf8…`). Each agrees across every
program for its target.

| Program | Offers | Data columns | Active slots | Devices |
| --- | ---: | ---: | ---: | ---: |
| Inequality, one OR | 11 | 11 | 30 | 48 |
| Inequality, one at a time | 256 | 256 | 775 | 783 |
| Inner product, one OR | 255 | 255 | 518 | 780 |
| One coincidence | 62 | 32 | 72 | 201 |
| Two ORs | 30 | 30 | 69 | 105 |
| Two coincidences | 28 | 16 | 41 | 99 |
| Eight ORs | 8 | 8 | 31 | 39 |

`slots` checked 3,776 full cases up to four
bits, 1,197,948 port transitions. `pulses`
checked 17 raw cases at 19,577,992 port ticks.
Adding a challenger costs another three devices
and a seal slot. Revealing 55 in place of 51
at fixed x = 165 changes the sampled answer
from zero to one, at 1,183 and 1,187 raw ticks.
Compare the [shared flag](collective-axes.md)
on exactly this input.

### Connected comparison

Run [rectangle_small, rectangle_costs,
rectangle_gain and rectangle_zero](../../scripts/collective/rectangle_pins.py).
Allow 1.6, 2.1, 4.5 and 2.2 million source
chip edges respectively at a clean commit
under the [usual conditions](collective-arbitration.md#replay-decision).
Expect 7, 4, 4 and 2 sessions. Compare the two
unequal labels and eight-slot intersection, both
programs using two slots, and the same competing
inputs with the original and shared zero flags.
Retain the two-bit error. Record the local changes
even when both public votes match. Do not attempt
the 780 and 783 device runs on this budget.

## Panel replay

Four simultaneous source pilots at clean
`d04a6dc9`. Each file records the full host
traffic. The corresponding 16 raw cases match
field by field including the 350-clock offset.
`separate-zero` is additional. It checks both
votes against `axes-15-255` while requiring
a change to the individual results. The
[checkpoint pilot](collective-checkpoints.md#the-ninth-vehicle)
has 13 more agreements with the raw cases.

| Local attempt | Sessions | Chip edges |
| --- | ---: | ---: |
| rectangle-source-01 | 7 | 1,037,797 |
| rectangle-source-02 | 4 | 1,768,076 |
| rectangle-source-03 | 4 | 3,974,060 |
| rectangle-source-04 | 2 | 1,942,630 |

For x = 165 and y = 51,55 the result is
zero,one. In the last two rows 55 challenges
51 by changing only bit 61 of a private input
packet. The first three are two-publisher
runs. Elapsed time is in guard clocks,
service summed in each host port's local clocks.

| Program | Devices | Commands | TX bits | Service | Elapsed | Samples |
| --- | ---: | ---: | ---: | ---: | ---: | --- |
| Eight OR | 39 | 265 | 3,548 | 65,135 | 2,731 | 841,845 |
| Two OR | 105 | 849 | 20,120 | 208,977 | 3,795 | 1,473 and 1,469 |
| Two paired | 99 | 698 | 11,458 | 171,619 | 3,011 | 1,025 and 1,021 |
| One paired | 204 | 1,708 | 40,961 | 420,524 | 3,907 | 1,533 and 1,537 |
| One shared flag | 198 | 1,658 | 38,701 | 408,214 | 3,851 | 1,501 and 1,505 |

Both simultaneous contacts help when the number
of export slots is fixed. With unrestricted
exports the elementary eight-term parity has
less work throughout this comparison.

### Replay decision

Run the six registered suites from `PANEL` in
order on a clean commit. `panel-suites-01`
found all 165 suite names distinct. Allow 13.6
million chip edges per cut and simultaneous
source regeneration under the usual
[comparison rules](collective-arbitration.md#replay-decision).
Require 30 sessions, 13,522,394 edges and
trace digest
`2d32152fbc99ef55bbef355f65bac985cbedf1bab0d2fd07f0f4763999fa25f9`.
Include the negative result for two bits. Preserve
all five pilots with inputs, digests, status,
timing and control results in `build/collective`.
No physical conclusions.

### Panel result

Clean start `36fa638f`, `build/collective/panel-01`,
5,480.706 seconds. All 30 sessions and
13,522,394 chip edges on each digital cut
agree with the trace digest above. The two
suite result sets are identical with digest
`3d9bd314d00dba5b12ef3b96058ab8a058b87113328f53509e9753831d36c20a`.
All fields of the five source pilots match
except the source-only flag and simulator
partitions. This includes the two-bit
counterexample and the differently priced
repairs. The work already running at the
[consolidation decision](collective-language.md)
ends here. Preserve the full local run, the
five pilots and their controls. No measured
board timing or physical signoff.
