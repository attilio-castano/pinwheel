# The price of choosing who stays

Imagine accepting requests in pairs. If three
controllers volunteer, specify which one keeps
responsibility for the next handoff. Can that
rule cover *every* odd attendance, and can the
controllers follow it without sharing the list?

Use the [two-offer slot](collective-reciprocity.md).
Each port may speak on the left, speak on the
right, or listen. Two public presences feed two
local masks. A hit removes that port for the
remainder of this program. The initial set varies
over **all** subsets of the same n ports. No
additional live helpers. Every word here has full
renewal. One step costs 12 guard ticks in this
encoding. Charge upload, readout and clocks
separately.

## One bit versus one name

Require the final presence to be parity. Under
these hypotheses an odd set leaves **exactly
one** of its members. The cheapest program takes
n−1 steps and has a tree structure. Now specify
the identity of that member. Among possible rules
the worst minimum length is exactly

    1 + (n−1)(n−2)/2       for n ≥ 2.

| Members | Any witness | Hardest witness | Extra guard ticks |
| ---: | ---: | ---: | ---: |
| 4 | 3 | 4 | 12 |
| 8 | 7 | 22 | 180 |
| 16 | 15 | 106 | 1,092 |
| 32 | 31 | 466 | 5,220 |
| 64 | 63 | 1,954 | 22,692 |

The [16-member pilot](collective-reciprocity.md#the-same-population-two-selection-rules)
compares both ends. It also reports much more
than the 1,092-tick difference between the two
active programs. The table concerns the abstract
instruction count. Storage limits, drain and
synchronization can rule out a particular packet.

### Why triples suffice

First [check parity on sizes one to three](collective-reciprocity.md#what-the-tests-guarantee).
Label each unordered pair by the time of its
first conflict in either direction. On a triple
the unique earliest pair cancels, leaving the
third member. Every larger set contains a pair
which comes first against every possible third
member of the set. It is safe to delete that pair
and run the **same** word on the rest. Until it
cancels, neither member can influence another.
This gives the [removal rule](../../Pinwheel/Collective/CancelOrder.lean)
and the [complete interface](../../Pinwheel/Collective/CancelTriple.lean).
Agreeing on those names is equivalent to agreeing
on the surviving set on every input. Order of
pairing, pulse trace and private dates have their
own specifications.

Give the compiler a list of requests. Leaving z
on {x,y,z} imposes xy before xz and xy before yz.
If the inequalities cycle they cannot be clock
times. Otherwise order the pairs accordingly
and visit one at a time. Missing requests can be
filled by any such order. The [compiler](../../scripts/collective/cancellation.py)
uses a topological sort, reports a cycle on
failure and checks the requested triple answers
after compression.

### Why the bound matches

* For the [upper bound](../../Pinwheel/Collective/CancelCompress.lean),
  scan the pair order backwards. If the endpoints
  are still disconnected, join their components.
  The edge cannot be the first of a triangle.
  Both other edges would already connect the
  endpoints. Save all n−1 joining edges for a
  **single** final left versus right decision
  following the two colors of the tree they
  form. Every other crossing pair has already
  met. This preserves the specified strict
  minima and costs one plus the number of
  non-tree edges.
* For the [lower bound](../../Pinwheel/Collective/CancelDemand.lean),
  force a chain of times. On five members take
  the consecutive pairs 02, 04, 03, 13, 14, 24,
  34 with 23, 12, 01 reserved for later. For
  example on {0,3,4} leave 3 so that 04 must
  precede 03 and 34. The general
  [construction](../../Pinwheel/Collective/CancelChain.lean)
  starts from the last pair, prepending a
  star of n−2 edges around each new member.
  For a current first edge zy, the new member
  x visits everyone except z, finishing with
  xy. Keep xz for later. Each consecutive pair
  of edges now shares an endpoint and the
  third edge of their triangle is still pending.
  Prescribe the first edge on each such triple.
  The resulting forced chain grows by exactly
  n−2 at this step. Even arbitrary drop masks
  cannot evade these time comparisons.

[Cancel.sharp](../../Pinwheel/Collective/CancelWorst.lean)
combines both arguments. It applies to every
finite list of distinct members of length at
least two. The one-member and empty programs
need no step. The proof does not require a
gate simulation or a particular Python ordering.

## Connecting this to a running protocol

Check the stronger interface in Lean. For a
reciprocal program, one joint presence should
cost exactly two live members. Prove that the
drain address is half the difference in live
counts, and that the last one-sided probe
observes the witness. Track the first successful
pairing time at every participating detector.
Include the eligibility load and the last probe
in the accounting. Use the same assumptions as
the [raw clock theorem](collective-reciprocity.md#what-the-theorem-checks).
A proof about the reached guard states leaves
the host programs and pin connections as
separate obligations.

## Searching between the two bounds

Does a seemingly richer mask help when the
target is a rule of selection? Try reducing
any parity word to reciprocal actions in the
same slots. Then search for the shortest
implementation of partial rules. A state can
record the pairs that have met, regardless
of the order. Every still attainable live set
is independent of these edges. Test which
two groups could legally meet next. Compare
a search over such cuts against the costs of
both the tree and the spanning tree compilers.
Ask how many distinguishable rules can be
stored, and how much of the comparison graph
has to be read to check a new rule.

Use the [existing limits](collective-reciprocity.md#limits)
and a single proof thread with fresh
`cancel-proof-*` names. Specify finite search
domains and predicted checks here before running.
Prefer a structural proof to exhaustive tests
at larger sizes.

### What the guard can observe

The [receipt rule](../../Pinwheel/Collective/CancelReceipt.lean)
is more general than parity. In any program with
full renewal the detector spends a credit for
every slot from the first loss through the end.
Its balance after the blank therefore gives the
index of first loss (or length for no loss).
[Conservation](../../Pinwheel/Collective/CancelPairs.lean)
needs the extra assumption of reciprocal slots
with at most one effective pair per step.

[Cancel.attendance](../../Pinwheel/Collective/CancelAttendance.lean)
combines these facts with the
[digital premises](../../Pinwheel/Collective/CancelPhysical.lean).
Start from a nonempty group and load any subset
of size k. Run the cancellation program and
a one-sided probe. If the length of this entire
program is L, the first detector stop for an
absent member has index zero. Members paired at
slot j have index j. At index L an odd input has
exactly one remaining member, the requested
witness. Index j means the detector fetches HALT
at raw tick E+12j+4, with E the end of private
TX. The probe returns the low bit of k and the
policy lookup uses address ⌊k/2⌋.

These are model deductions, conditional on
prepared guards, the contact streams, clear
drain, passive lines and a connected RX with
stable table data. The packet loader, board
capacitance and physical sampling margins are
outside this theorem.

## How much description does a rule need?

One integer per pair may be enough. Record
only how often the pair cancels first in a
triple, with values 0 through n−2. This is the
in-degree vector of an acyclic orientation of
a hypergraph. Its vertices are **pairs** and
its hyperedges are the three pairs in each
triple. See the discussion of
[hypergraphic polytopes in Section 3.2](https://tmuetze.de/papers/jump5.pdf#page=19).
The representation has a second purpose here.
Try using the same counters to find the next
legal instruction.

Start with the complete graph. At edge xy
compare the stored number to the number of
**common neighbors** still adjacent to x and y.
If equal, try removing xy. Never decrement any
stored number. All the triangles this removes
were supposed to choose xy anyway. Repeating
this should either realize the vector or find
a contradiction. For a parallel instruction,
every newly visited pair must pass this test.
The new pairs in a legal cut must avoid hitting
the same remaining triangle twice.

The candidate storage cost is about
C(n,2) log₂ n bits. Try for a matching lower
bound by choosing a separate permutation for
each row of a rectangular grid, doing all
cross pairs first, then recursively making
independent choices in **both** halves.
Existence of an efficient representation does
not imply cheap upload of that many bits on
today's interface. Measure the compiled size
separately.

### How the counts recover the names

The storage prediction holds. Suppose a pair
somehow lost a triple to a different pair while
its count did not decrease. It must have taken
a triple it used to lose. But the old winner of
that triple occurred strictly **earlier** in the
original program. Choosing the earliest pair to
suffer a loss gives a contradiction. In fact even
a coordinatewise increase is impossible.
See [Cancel.decode](../../Pinwheel/Collective/CancelDecode.lean).
The [canonical encoding](../../Pinwheel/Collective/CancelCode.lean)
lists scores in order of the pairs in the given
roster. Equality is equivalent to agreement on
all final survivor names between valid programs.

### Nearly optimal storage, even for a single question

There is a simpler large family than a recursive
grid. Member zero ranks everyone later in the
queue, then member one ranks everyone after one,
and so on. In queue order let each still free
member claim its favorite remaining partner.
Program the row by visiting its pairs in order.
A triple with i first and either j or k later
reveals whether i prefers j to k. The preferred
one leaves with i. The other is the survivor.
No two profiles agree on every such question.

For n members write M = C(n,2). Give a decoder
the triple and a nominee. It needs just **one**
answer bit, whether the nominee remains. Give
the sender the entire rule and no information
about that later question. Any fixed b-bit
description meeting this specification satisfies

    ∏(r!, 1 ≤ r < n) ≤ 2^b.

The [proof](../../Pinwheel/Collective/CancelNominee.lean)
even restricts the sender to reciprocal programs
at the **same** length, by compressing each
[ranking profile](../../Pinwheel/Collective/CancelMenus.lean)
first. It applies to an arbitrary encoder and any
decoder allowed to see only that description and
the question. It does not bound an interactive
conversation, public preprocessing of a known
rule or a question known to the sender.

Packing the M scores into [one integer](../../Pinwheel/Collective/CancelRadix.lean)
in base n−1 costs at most b+3M−(n−1) bits.
At n = 2 the single possible digit is zero.
For the inequality use (n−1)^r ≤ r! times
the number of nondecreasing lists of length r
over n−1 alternatives. Such a list takes at
most r+n−1 binary positions by marking items
and separators. Multiply over the rows. The
[integer proof](../../Pinwheel/Collective/CancelSpace.lean)
uses the same Pascal recurrence as the
[one-batch bound](collective-rounds.md) on a
different problem.

| Members | Bits forced by rankings | Bits sufficient by scores | Raw triple choices |
| ---: | ---: | ---: | ---: |
| 4 | 4 | 10 | 4 |
| 8 | 37 | 79 | 56 |
| 16 | 256 | 469 | 560 |
| 32 | 1,494 | 2,458 | 4,960 |
| 64 | 7,941 | 12,051 | 41,664 |
| 128 | 39,786 | 56,805 | 341,376 |
| 256 | 191,572 | 260,936 | 2,763,520 |

The last column counts ternary decisions. The [64-member row](../../Pinwheel/Collective/CancelStorage.lean)
has direct kernel checks for both prices.
Consequently the leading storage cost is
M log₂ n, with linear uncertainty in M.
The same count encoding does **not** specify
the actual matching schedule or preserve its
timestamps.
