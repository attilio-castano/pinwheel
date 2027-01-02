# A table lookup that hands the next bank its address

Can the [two-mask language](collective-admissions.md)
move an active address from one owner to another
**without the compiler knowing the table**? Think of
chasing a private next-hop field. At stage t, owner i
knows its own row f_t(i) only. Nobody knows in advance
which row will be reached. The required result is one
bit stored by the final owner. Disallow host decisions
and intermediate reloads. Price replication, active
information, shared contacts, and latency separately.

## Predictions before testing

Try two banks L and R of q parties, three devices per
party with the same profiles. The sender begins with
exactly one live address, say i. Every receiver is
live. A relay in L now drives the bus read by all
detectors in **R**, and vice versa. Give each bank
its own strobe. These are four shared lines and
local Y lines. No new silicon.

1. Assign public, pairwise incomparable binary labels
   C(j) of length m to the q addresses. For example
   take distinct subsets of size floor(m/2).
2. In m slots, every sender x privately offers
   C(f_t(x)) and never drops. Since only i is live,
   the public yes bits are exactly C(f_t(i)).
   A receiver j drops on a yes at every position
   **outside** C(j). Nobody reads an address into a
   processor. At the end j survives just when
   C(f_t(i)) is contained in C(j), singling out the
   destination.
3. Simultaneously let the receivers offer zero at
   every slot except the last, where their strobe
   is entirely shut. Their live set cannot become
   empty because the matching label always stays.
   Their reverse pulses at five maintain the mutes
   on the sending side. In the final slot their
   silence releases the entire old sender bank.
   It is free to receive the *next* address.
   Reverse directions with no reset or host round.
4. Initialize from all live with one true offer and
   deletion of every initial address but one. At
   the end test an arbitrary final payload using
   an ordinary shared vote. Charge both operations
   and leave a blank before the drains. Include
   counter bills and the clocks until the last
   release.

If correct this gives m≈log₂ q slots per hop, with
six devices per address, instead of the q+2 slots of
a single-bank [arbitrary permutation](collective-revival.md).
The input and output representations differ. Unknown
private tables cost entire codewords for each row.
A direct next-hop transmitter with an ordinary
address decoder is another way to solve the problem.
This comparison concerns what the guard interactions
can do, with no decoding software at the port.

## Limits and variations

For a fixed nonadaptive label stream and one-way
deletion starting with every receiver live, expect
the exact capacity to be the central binomial
coefficient by the antichain bound. Prove this for
arbitrary detector masks. Equivalently one can give
the encoder extra, unused bits. Show how the model
changes if both a zero and a one can delete.
Look at clock offsets 4 and 8, each with its own
companion tick for renewal. Can two disjoint phases
obtain the binary bound in fewer raw clocks? Check
the real two-stage samples, self pulse, TX sink spans
and terminal exception before pricing a variant.
Don't assume an available reset contact on each
device.

For a communication comparison, vary the input
address, final predicates and stored tables
independently. Even one hop should force a one-shot
table message to distinguish q^q functions. See
whether that grows with depth for permutations,
and state what can already be done online with
ordinary interactive messages. Test multiple
lookups, unopposed and missed renewals, and a
one-row change that reroutes the whole computation.

Use the [existing resources](collective-protocols.md#initial-allocation)
with one search thread, at most 30 minutes, 100
million abstract transitions or modeled guard ticks
and 1.9 million live states per partition. Select
pin replays and register them separately after
host checks. This is a digital test. No new layout
or physical fan-out assumptions.

## Stronger target with a one-bit comparison

Initialize using the same receiving rule. In m boot
slots all R parties offer one. Veto the early strobe
through a separate request port to transmit C(x) for
the unknown starting address x. L sends nothing.
All R parties remain live through boot. Then perform
d hops. The offers are preprogrammed entirely from
the private tables, with no copy of x at any sender.
Probe a **chosen bit of the address at any chosen
hop**, including intermediate hops, in one RX reply.
The tables and input schedule do not need to know
which position is monitored.

For a fixed table message prepared without x or the
reader choice, predict a lower bound

    ceil(log₂((q!)^d)).

Restrict to permutations. All one-bit queries recover
all prefix maps, since the public labels distinguish
the addresses. Successive prefix maps determine each
permutation by surjectivity. The lower bound also
applies to a single simultaneous batch of binary
ORs, even with the entire request given free to the
decoder. An ordinary interactive algorithm can share
one address per row visited. There is no such lower
bound for that algorithm.

Try m=10, q=252, d=16. This uses the whole middle
layer of binary labels. Predict 170 data slots, a
blank, E and closing dates as in the scheduler.
That gives 6,115 clocks including boot and fixed
release. Even charging all four shared binary lines
on every clock gives 24,460 positions, hopefully
strictly below the bound. Price all private work as
well. Select at most one t+4 observation on either
bus for each trial. Try two local select clocks and
two ordinary counters with their idle markers tied
together. Only one counter can receive a data hit.
The earlier marker should read the OR of the two
bits in a single receiver by a common two-date table.
No shorting the two public buses together. Try
a changed address with an avalanche of intermediate
changes and a single different reply datum.

Check counts algebraically and in the host model
before authorizing replay. Examine cases where all
other data are fixed and shifting the request,
deleting the reverse pulse or failing to silence
it breaks the lookup.

## Wiring generalization

Let each bank have one incoming bus and one outgoing
bus. Allow an arbitrary supported bank to furnish
that input, with fan-out on the outgoing side. Prove
one slot, composition and bounds at this level so
the same result includes self-feedback, reciprocal
banks and longer cycles. In an even ring expect
every other bank to hold an address. Each can hand
it to its successor while its own predecessor keeps
it alive, then clears it on the last slot. All
addresses should move one bank at once. A fork
could make two copies of an address with different
downstream tables. Price all bank hardware. There
is no claim that a ring is an economical general
interconnect. This is a proof target under the same
limits. Begin the pin tests with two banks.

## The network theorem

[Banks.tick](../../Pinwheel/Collective/BanksStep.lean)
allows an arbitrary function wire from receiving banks
to sending banks, all with a common finite installed
list. No topological ordering of this function is needed.
The private pins at 0 and 1 are known at the boundary.
Thus **every** relay can be solved, and then each
detector uses its own bank's evolving private contact
and a **different bank's actual resolved bus**.

[Composition](../../Pinwheel/Collective/BanksTape.lean)
concatenates all public words and adds the individual
bills after applying the previous state. For a tape
of N slots, count even the slots whose local strobe
is shut. Add a final all-bank blank. With N+1 credits
per guard, [Banks.program](../../Pinwheel/Collective/BanksBounds.lean)
gives every bank's strobed answers, the full public
levels and both private dates. As in the single-bank
proof, START states, raw input equations, taps and
closing contacts are assumptions. This theorem is
independent of any particular choice of address code.

## Programs on alternating banks

[Handoff.physical](../../Pinwheel/Collective/HandoffPath.lean)
now identifies the word sampled at offset four on
**each bank's actual bus** with the sequence of
address codes on the chosen path, followed by one
blank. It applies to any sequence of private maps
into the installed addresses. Permutations are only
needed for the later cost comparison.

1. [Setup](../../Pinwheel/Collective/HandoffSetup.lean)
   uses any assignment of sending and receiving sides
   such that each incoming edge crosses sides. All
   live senders in a single bank must agree on the
   label being emitted. One matching live receiver
   suffices for the reverse signal.
2. [A block](../../Pinwheel/Collective/HandoffBlock.lean)
   leaves exactly those initially live receivers
   whose labels contain every transmitted one.
   Every *old* sender is live again. Directed
   noncontainment among installed labels gives
   a unique new live address per receiving bank.
3. [Loading and walking](../../Pinwheel/Collective/HandoffJump.lean)
   starts with all live and a common strobe request
   per sending bank. Next, turn off all vetoes.
   All senders offer their own destinations, even
   if they are silent. There is exactly one active
   address per sending bank. Repeat in the opposite
   direction for the next table.

For m positions and d hops the number of slots before
the blank is exactly m(d+1). The statement includes
alternating even rings and copying by fan-out. The
hardware, connections and service work all scale with
the banks. The proof is conditional on installed
guards and raw contacts. A decoder selecting one bit
from either line remains a separate test.

This is a version of [pointer chasing](https://arxiv.org/abs/2508.19158)
with fresh tables at each hop, a variable initial
address and a query about an intermediate bit.
The cited two-party lower bounds are for another
model. None are imported into this calculation.

## Bound strategy

For the label bound, implement the classical symmetric
chain proof of Sperner's theorem in Lean. See
[Srinivasan on the de Bruijn–Tengbergen–Kruyswijk construction](https://www.math.iitb.ac.in/~mks/papers/lbtk.pdf#page=1).
When adding one coordinate to a chain w₀,…,wᵣ, put
0w₀,1w₀,…,1wᵣ in one chain, and 0w₁,…,0wᵣ in the
other. A chain holds at most one usable word and, if
nonempty, reaches the middle. Check the exact address
count at ten positions. Also allow an arbitrary final
hop in the one-batch proof. The last table need not
be invertible to recover it using the earlier queries.
This would strengthen (q!)^d to (q!)^(d−1) q^q for d≥1.

## Exactly 252 addresses in ten deletion positions

[Layers.arbitrary](../../Pinwheel/Collective/LayersDrop.lean)
bounds the number of possible destinations by the
middle layer for any m. Allow each receiver its own
private permission mask. For each destination allow
**any** resulting sequence of yes, no and common reset.
A reset can even depend on the data. Read the history
from newest to oldest. Keep the yeses after the last
reset. A row survives exactly when those marked ones
are contained in its mask.

If one destination's effective marks were contained
in another's, the first would leave both alive.
Thus different destinations require incomparable marks.
This explains why adding a common reset can transform
the dynamics of one-hot **inputs**, yet buys nothing
when decoding a word from a fresh all-live bank.

[The order](../../Pinwheel/Collective/LayersCodec.lean),
[chain lift](../../Pinwheel/Collective/LayersRaise.lean),
[partition](../../Pinwheel/Collective/LayersCover.lean)
and [Sperner proof](../../Pinwheel/Collective/LayersSperner.lean)
give the matching upper bound. Each strict chain
can contain at most one mark and contains a middle
word if nonempty. The flattening of all the chains
is a permutation of all words. Pascal's recurrence
gives **252** at ten. The
[matching codebook](../../Pinwheel/Collective/LayersLabels.lean)
is the complete list of ten-bit words of weight five.
More generally every middle layer satisfies the
exact noncontainment hypothesis in Handoff.physical.

The theorem requires the full live set initially,
one common outcome per position and fixed private
permission bits independent of the queried address.
A local release of selected old losers or a separate
deletion triggered by a zero changes these premises.

## Certified comparison for a single query

[Pointer.exampleCost](../../Pinwheel/Collective/PointerSample.lean)
connects the network and fixed-message models. For
252 addresses, a start x, 16 arbitrary tables, any
hop i from 0 to 15 and any label position j from
0 to 9, take the OR of the low indicators on both
buses at

    t + 12(10(i+1)+j) + 4.

This gives bit j of the label of fᵢ(…f₀(x)).
[Only one bank](../../Pinwheel/Collective/PointerIndex.lean)
can answer yes at this instant. Both counters can
therefore use **one shared local select clock**.
Keep the data wires separate. Only after counting
do the independent idle markers share a connection.
This reduces the prediction to 1,520 devices, counting
all 1,512 private devices and eight others (two
strobes, request, select, two counters, table and RX).
The theorem ends at the two sampled buses.

For a [fixed b-bit message](../../Pinwheel/Collective/PointerBatch.lean)
prepared from the sequence of tables, the decoder
may use x,i,j for free. Answers to all such questions
determine every prefix map. The first fifteen
permutations can be chosen independently. Their
successive compositions reach every possible row,
so **all** last tables can also be distinguished.
The [permutation construction](../../Pinwheel/Collective/PointerSwap.lean)
inserts one new input and exchanges its output with
an old one or itself. The [class proof](../../Pinwheel/Collective/PointerClass.lean)
recovers these choices and the final arbitrary rows.
The numeric labels follow
[lexicographic order](../../Pinwheel/Collective/PointerLabels.lean).

Lean checked both strict inequalities

    2^26790 < (252!)^15 × 252^252 < 2^26791.

Consequently **26,791 bits or more** are required
in that model, even for a one-bit answer with all
three query fields at the decoder. This is a lower
bound, with no claim of optimality over sequences
including early mergers. At 6,115 wall clocks there
would be a margin of **2,331 positions** after charging
all four shared lines. A faster fixed transmitter,
distributed side information or feedback changes the
comparison. There is no elapsed-time bound on a
processor with direct access to the tables.

## Host checks to run

Use the [two-bank compiler](../../scripts/collective/handoff.py),
[raw model](../../scripts/collective/inhibition_raw.py)
and [host tests](../../test/test_collective_handoff.py).
Enumerate every three-hop binary table sequence and
every query, then every two-hop ternary sequence and
initial address with selected queries. Include these
two one-bit faults in a three-hop binary walk.

* Suppress the reverse pulse one slot early. The
  nonaddressed party should wake early and combine
  its incompatible row with the selected answer.
* Keep the reverse pulse in the last slot. The old
  sender should retain just one address instead of
  all. It can then lose every address and fail
  to answer its next query.

Also probe a single intermediate row change. Try two
large trials with private table data fixed. Use
fifteen permutations and one deliberately noninvertible
table. Fix the last table so the two chosen initial
addresses yield complementary labels. This gives a
clear two-packet comparison (one data request and
one reply changed), independent of the lower bound
for arbitrary inputs. Expect a two-bit change at
TX positions 12 and 15 on the request port, giving
different addresses after each hop. The query reads
bit zero of the last label. Check strobe selection
and both idle markers. The
[pin schedules](../../scripts/collective/handoff_pins.py)
remain unregistered until the host checks.

### Pin budget

After the host tests run `handoff_small
handoff_faults handoff_row` in the source model.
Allow one million chip edges. Then run
`handoff_panel` with at most 18.7 million
(18,589,600 predicted for the pair).
Count edges from cold boot through release on
all ports. Use the same inspection and retention
rules as [arbitration](collective-arbitration.md#replay-decision).
Defer RTL and guard-03 runs until the source
scripts, counters and negative controls agree.

## First connected source checks

`handoff-test-01` passed all five host tests.
`handoff-source-01` checked nine sessions with
380,688 chip edges. The same binary walk
0→1→1→0 gave probe results 1,1,0 at successive
hops. Editing two encoded bits in the private
three-address row changed 1→2→0→1 into 1→2→1→0.
Only the single monitored RX reply changed.

Shortening the reverse communication one slot
too much turned a zero into a one. Extending it
one slot too far turned a one into a zero. Both
are accepted transcripts. Erasing the old state
at just the last slot is part of the protocol.

## Source comparison with all 16 hops

`handoff-source-02` (schedules from `9ccbd629`)
passed in 637 seconds. Each trial had 1,520 devices
and independent host ports. Each cost 13,171 commands,
3,243,608 transaction clocks summed over ports and
347,618 TX bits. The four global lines and 507 local
connections stayed fixed. Elapsed time from reset
through release was **6,115** clocks per trial,
9,294,800 device clocks. Two changes in one request
selected different addresses at every step.

```
  0 →   0 →   6 → 138 → 109 → 118 → 169 → 129 → 145
    →  12 →  86 → 203 → 213 → 171 → 132 → 128 →   0
  1 → 215 → 117 →  79 → 249 → 189 → 192 →  61 → 227
    →  70 →  27 → 137 →  18 →  94 → 216 →  98 → 251
```

The query at the end reads the first label bit.
The first sample took place at clock 2,403 after
installation, the second at 2,399. Only one RX
reply changed. In the source model the earlier
marker selects the other result by changing the
sampling time. The data stored at the reader are
identical. This achieves the predicted **2,331**
position margin against the fixed-message bound.
The bound concerns the whole family. The two
examples illustrate propagation with a fixed service
schedule. Directly reading a known row locally
would be much cheaper if the address were available.

### Replay decision

Select `handoff_small handoff_faults handoff_row
handoff_panel` in that order. Predict 11 sessions,
18,970,288 chip edges, trace
`4f3515d4680fb4455b43362bb981cc0d79c29058b2b9dcb089eefd6dc88ca517`.
Allow 19.1 million chip edges per digital model and
per regenerated source comparison. Use the same
[replay rules](collective-arbitration.md#replay-decision).
Require all fields of both source pilots apart
from the expected source flag and partitioning and
identical RTL and guard-03 functional reports.
Include the two deliberate reverse timing errors.

### Joined digital comparison

`handoff-01` at `5522af73` completed in
6,941 seconds. All 11 cold starts, 18,970,288
chip edges and the predicted trace digest
matched. The RTL and guard-03 suite JSON files
were byte-identical. Result digest
`23ec1dd4d8b94c167f95ed44a232b1108d0eb11b3a404a1e683c280b7548291b`.
The comparison against both source pilots
passed under the rule above. This includes
the two incorrect results for displaced reverse
release. Keep the local `passed.json` and suite
files alongside the pilots. Reproduction needs
the local [digital inputs](collective-arbitration.md#replay-decision).
It does not certify routing, line loading or
clock tolerance in a device.
