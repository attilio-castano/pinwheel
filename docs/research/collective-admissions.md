# Can the bus decide every admission?

The [auction](collective-arbitration.md) transmits the
same bit twice. What happens if the first copy says
**who may speak** and the second says **who must listen**?
Try interpreting the second as a private conflict row.
One shared data wire, one clock window and the same
three devices per participant. Every program and request
time fixed in advance. Each person can stream their own
conflicts without collecting anyone else's. Give one
additional port the request mask, independently of the
graph.

## Two masks per slot

Give every participant a live bit, initially one.
Let L be the set of live bits, A the offered speaker set,
D the set inhibited by a yes, and w a common enable.
The new interaction to test is

    answer = w AND (L intersects A)
    L'     = L minus D if answer else L.

Program the first data cell with membership in A.
Independently program the second with **nonmembership**
in D. The third always releases. Assert a common veto
on S at tick 0 exactly when w=0. Preserve the tick at
1. A neutral live participant that always offers zero
and is never inhibited guarantees the common pulse at
5 even if all data participants have been inhibited.

At tick 4 a live participant is inhibited precisely if
B is low and its second cell sinks. Its own first
data cell is gone. At 5 and 6 an uninhibited participant
always releases Y. An already inhibited participant
should renew at 4 or 5 regardless of these offers.
The blank between programs allows everyone back in.

1. A binary auction is D=complement A, w=1, with
   at least one survivor after each step. Disable D
   after the last priority bit for **nondestructive**
   reads of arbitrary fields from all tied winners.
   No reset or second auction for the next field.
2. To compute NOR of any older live bits, put them
   in A and put a fresh numbered cell in D. It now
   stores that NOR. Test a whole circuit in this
   language, including multiple uses of one result.
3. To schedule jobs, give job j one chance to speak.
   It is admitted iff it requests service and has no
   conflict with an earlier admission. Its yes knocks
   out every later conflicting job at once. Probe an
   arbitrary function of the total by the timing table.
   For a known job, inspect its own decision directly.

Thus each admitted bit x_j should be an enabled NOR of
earlier bits selected by the private row at j. With
an undirected edge for every conflict, this is the
ordered greedy maximal independent set on the requests.
The relation to NOR circuits is classical. See the
[construction in Greenlaw, Hoover and Ruzzo, §7.1](https://homes.cs.washington.edu/~ruzzo/papers/limits.pdf#page=105).
Here try doing the work by conditional suppression
inside one ongoing transfer per port. The graph can
change without a connection change. There is no
maximization of the number admitted.

## A one-bit comparison

Take n vertices, M=n(n−1)/2 independently controlled
edges, each specified at the later endpoint. The
request mask is a separate input. The only required
output is the **parity** of the number admitted.

Conjecture that even if a collector knows the entire
request mask, a one-shot binary message about the
graph must have M positions in the worst case.
Indeed, ask for exactly i and j. Then one is admitted
if they conflict and both otherwise. In particular
no two graphs can have the same fixed message.
The same argument applies to one batch of any
simultaneous OR encoders, since the OR of just the
graph-side messages would be a sufficient message.
Allow arbitrary local computation or even central
preprocessing of the whole graph. The request mask
must be unavailable to the graph encoder. The full
edge list attains the bound with that side information
at the collector. Without it, sending the request as
well costs another n positions.

This is a comparison to one batch. With public binary
feedback and adaptive computation, the request owner
can publish n bits, then each vertex can announce one
answer in turn for another n bits. Every such vertex
can use its local conflict list and the entire earlier
transcript. Try pricing the public signal, the elapsed
time, the private offers and the control work of the
Pinwheel implementation separately.

## Target before testing

At n=256 there are **32,640** required positions in
one batch. Use 257 parties including the neutral one.
Try 256 data slots and a blank. One ordinary strobe
with one extra mask source vetoing tick 0, and four
reader devices. Every position observed at t+4,
a 257-bit public parity table, one RX bit. Predict

| Quantity | Cost |
| --- | ---: |
| Devices | 777 |
| Independent host ports | 777 |
| Data clocks through the blank | 3,084 |
| Private TX bits per party | 1,031 |
| End of private TX relative to first slot | 4,122 |
| Fixed release relative to first slot | 7,202 |
| Wall clocks from cold through last release | 8,523 |

Test a one-edge change with a long cascade of changed
decisions and an eventual parity change, without any
intermediate commands conditioned on the cascade.
Include an equal-size pair with different admitted
sets, and two different request masks on a fixed graph.
Check an independent greedy schedule, raw timing,
the transmitted letters and all private completion
dates. Try deleting the neutral participant where an
empty live set would erase old losses. Identify exactly
when this costs correctness.

First do a proof and bounded host tests under the
[existing limits](collective-protocols.md#initial-allocation).
Allow 30 minutes on one thread, under 1.9 million
live cases and 100 million modeled guard ticks or
abstract transitions per study. Retain failures.
Choose public-pin cases after this check. These are
digital tests. A passive bus with hundreds of loads
would need its own physical design and timing checks.

## One-slot theorem

[Inhibit.execute](../../Pinwheel/Collective/InhibitSlot.lean)
connects actual Ready executions through a single raw
slot. It takes initial states, an exact credit balance
plus a positive reserve, and the
[raw wiring](../../Pinwheel/Collective/InhibitWiring.lean).
There is **no hypothesis about the resolved answer**.
Only two private contacts are read to determine relay
eligibility, with three others for inhibition. The
remaining seven can be arbitrary.

At 0 and 1 the detector pins are fixed by the incoming
state. Thus the relays' entire 12-tick traces are known
first. Resolve them, then drive that collective
trace back through every detector. The latter check
uses its own evolving output. The
[finite tables](../../Pinwheel/Collective/InhibitTable.lean)
are kernel reductions connected to
[the engine step](../../Pinwheel/Collective/InhibitRun.lean).
No sequential scheduling of the real devices is required.

Tick four carries the enabled live vote. Tick six says
there was a live party without an enabled vote. Tick five
supplies the renewal pulse exactly on a data slot with
at least one live party. The next muted bit is

    renewal AND (muted OR (answer AND drop)).

The relay pays one credit per live data slot. The detector
pays exactly the new muted bit. An empty live set **revives
everyone** in a single slot. A permanent live party is
unnecessary when the schedule itself keeps one alive.
For nonempty ordered scheduling, the first vertex has
no predecessors. Keep it live and let it offer only
in its own slot. This supplies renewal for free. The
original 777-device prediction includes a separate
neutral party as a control. These proofs concern
interior slots. They assume exact digital contacts
and do not prove the TX generator or a connected
host installation.

## From START to the two private dates

[Inhibit.program](../../Pinwheel/Collective/InhibitClear.lean)
now proves the whole recurrence on arbitrary lists of
commands ending in a blank. Assume the guards have the
specified cells, post-START fetch states, quiet startup
tests, raw contacts and fixed end conditions. At every
slot both guard traces match. Reading the actual bus at
tick four of each slot gives the computed decision word.

[Concatenation](../../Pinwheel/Collective/InhibitSequence.lean)
threads the last state of the first program through the
next and adds their per-party bills. With N data slots,
[N+1 credits](../../Pinwheel/Collective/InhibitBounds.lean)
per guard suffice independent of the inputs. For final
balances N+1−a and N+1−b, T the tick following the blank
and E=T+4N+14, the last busy ticks are

    relay       T + 4(N−a) + 4
    detector    E + 12(N−b) + 4.

The proof keeps each detector connected to its own
output while the relay drains. It covers arbitrary
nominal slot counts for which the post-START assumptions
are satisfiable. In particular a physical remaining
field is only 16 bits. Generation, service, the parity
reader and analog timing remain separate obligations.

## Prediction for every private explanation

One more possible output needs **no additional slot**.
Suppose i is first inhibited by admission j, numbered
from zero. The relay at i should have paid j+1 credits.
Its detector should have paid N−j. Hence its detector
fetch should be E+12j+4. If no earlier neighbor was
admitted, predict E+12N+4. Try reading **the first
blocking job** from a completion date at every port.
Even an unrequested vertex learns the first admitted
job that would block it in the given order. Charge a
timing observation for this optional local output.
No job needs to fetch the global transcript or send a
diagnostic packet. These dates reveal private decisions
to anyone able to observe them. Include the result
in the previous host and pin budgets.

## A local certificate at no extra slot cost

[Admit.solve](../../Pinwheel/Collective/AdmitCircuit.lean)
proves the result on a finite installed list g containing
all N jobs. The board is indexed by natural numbers
for convenience. Only members of g have wiring, START,
HALT, slot or completion obligations. The minimal choice
is g = [0,…,N−1]. An extra neutral member has an empty
conflict row.

* [The reference rule](../../Pinwheel/Collective/AdmitGreedy.lean)
  decides requests in order and gives an independent
  set maximal among requested jobs. Each row only needs
  the columns to its left.
* [One slot per job](../../Pinwheel/Collective/AdmitJob.lean)
  implements that rule. A mute records existence of a
  conflicting earlier admission. Vertex zero has none
  and preserves the renewal signal.
* Let j be the [first blocking job](../../Pinwheel/Collective/AdmitFirst.lean)
  for i, or N if absent. The [exact bills](../../Pinwheel/Collective/AdmitPrice.lean)
  are a = min(N,j+1) and b = N−j. Therefore every
  detector returns the date **E+12j+4**. The sentinel
  can be read even at a job that did not request service.

The theorem gives the actual bus decisions at stride
12, the number of ones and every first-blocker stamp.
One final blank is included. A host observing its own
stamp can recover its earliest blocking neighbor by
one subtraction and a division by twelve. It needs a
local timer or an equivalent sampling circuit to do
that. Only the single parity bit is required for the
one-batch comparison.

## Exact price of a fixed message

[Admit.sharp](../../Pinwheel/Collective/AdmitSharp.lean)
proves equality for every n, including n=0 and n=1.
A **fixed b-bit graph message** with the entire request
mask supplied free at the decoder solves parity for all
inputs iff b ≥ n(n−1)/2 (pad a shorter solution with
zeros). The theorem states the attained minimum and
lower bound. [Two requests](../../Pinwheel/Collective/AdmitPair.lean)
reveal one chosen entry. Thus a correct message is
[injective](../../Pinwheel/Collective/AdmitEdges.lean)
on all lower triangles. The
[counting proof](../../Pinwheel/Collective/AdmitCost.lean)
takes every possible binary string into account.
Sending each edge at its own position attains equality.
All endpoints can offer simultaneously, each using
only its own row.

This also lower-bounds a batch of b simultaneous OR
observations. Any aggregate produced only by the
graph parties can serve as the message. The decoder
can add all the request-side offers itself. The
theorem permits centrally preprocessing the entire
graph and arbitrary deterministic computation at
the decoder. At n=256, 32,640 exceeds 2×8,523 by
**15,594 positions**. Even a complete one-batch
description of two binary wires for this many
clocks is too small under this information split.
If the request mask is already known to all graph
encoders, or later offers can depend on earlier
observations, this hypothesis changes. The two
stages of interactive broadcast described above are another
way to see the importance of that boundary.

What if the live set is **deliberately** emptied?
See the [revival experiment](collective-revival.md).

## Host checks to run

Use the [transducer](../../scripts/collective/inhibition.py),
[raw clock model](../../scripts/collective/inhibition_raw.py)
and [schedule](../../scripts/collective/admissions.py).
The raw model knows the two refractory times, resolved
signals, terminal pulse and START counts. The checker
compares every hit against the slot transducer, then
compares the returned dates and decisions with an
ordinary independent-set algorithm.

In [the host tests](../../test/test_collective_admissions.py)
enumerate all labelled graphs and requests through four
vertices, read every entry of a six-job graph from pair
parities, try both anchor designs plus the missing-anchor
counterexample, and change only edge (0,1) of a fully
requested 256-vertex path. The predicted admission strings
differ on all 255 later vertices. Counts 128 and 129
give different answers. On a path of length five **in
vertices** the count stays at three. The large run now
uses the 774-device version after the proof. This is
6,596,802 edges per session by prediction. The extra
neutral member remains a control on a small input.
The [pin harness](../../scripts/collective/admission_pins.py)
is unregistered pending those checks.

### Pin budget

If the host tests pass, run `admissions_small
admissions_controls admissions_pilot` through the
source model with at most one million chip edges.
Then run `admissions_panel` with 13.3 million
(13,193,604 predicted for the pair).
Count edges from cold boot through release on
all ports. Use the same inspection and retention
rules as [arbitration](collective-arbitration.md#replay-decision).
Defer RTL and guard-03 runs until the source
scripts, counters and negative controls agree.

## The first edge changes every later job

`admissions-test-01` passed the five host checks.
`admissions-source-01` compared 11 connected runs
(575,884 chip edges). They include the two- and
three-member control whose observed strings are
1010 and 1000. In the odd five-job path the two
counts are indeed equal despite four changed decisions.

`admissions-source-02` compared the 256-job path
with and without edge (0,1). Start with every edge
between consecutive jobs and request all jobs. The
admitted jobs are 0,2,4,…,254. After the edit they
are 0,1,3,…,255. The job-zero anchor keeps working.
At every input the detector date gives the first
earlier conflict among admitted jobs, or the designated
sentinel 256. For example, the first eight decoded
answers become

    256,   0, 256,   2, 256,   4, 256,   6
    256, 256,   1, 256,   3, 256,   5, 256

One bit in the data of a single host command changed.
Of the 5,938 runtime responses only the data bit and
checksum of the RX reply change, from zero for 128
admissions to one for 129. RX samples at 3,943 and
3,939 ticks after cold installation, respectively.
The remaining setup, service times and programs
agree. These are maximal sets in the specified order.
No guarantee of largest cardinality is needed.

| Resource per 256-job run | Cost |
| --- | ---: |
| Parallel ports and devices | 774 |
| Private graph bits | 32,640 |
| TX bits including masks and reader | 265,992 |
| Commands including upload | 8,260 |
| Aggregate transaction clocks | 2,036,870 |
| Elapsed clocks through release | 8,523 |
| Chip edges | 6,596,802 |
| B and S observations at one per line per tick | 17,046 |

This uses **15,594 fewer public observations** than the
one-batch lower bound, even charging the strobe on every
tick. The private uploads are substantial. The data
comparison needs the family of all graphs and variable
requests. A known path with one optional edge alone
would be easy to encode.

### Replay decision

At a clean commit run `admissions_small admissions_controls
admissions_pilot admissions_panel` in this order. The
13 pilots predict 13,769,488 chip edges and trace
`a5461a762a9371582d77fba1851283a6be97b1c1417a2650a8a04d4660860152`.
Allow 13.9 million edges per digital model and
per regenerated source comparison. Use the same
readback, resource and failure rules as
[arbitration](collective-arbitration.md#replay-decision).
Require agreement with both sets of source receipts
outside the model and partition metadata.

### Both replays reproduce the full cascade

At clean `56322439`, `admissions-01` ran in
4,850.094 seconds. All 13 connected runs agreed
with the earlier pilots, including the trace
digest above. The RTL and zero-delay guard-03
functional partitions reproduced 13,769,488
chip edges apiece. All four JSON suites agree
byte for byte between models. Their result digest is
`399c4b8b1e8a6d3cc54bf73e4ff9003e615e1a27a902655dc96b8cc37b01a1ac`.
Comparison with the two independent sets of pilot
reports excluded only the source-mode indicator
and physical grouping of simulator processes.
The changed first edge flipped all 255 subsequent
admissions. All local blocker dates were recovered
in both examples. Gate partitions replay the
assumed pre-edge inputs and the checker resolves
them from the returned outputs. This does not
measure skew, fanout, wire rise time or physical
operation of a connected 774-port system.
