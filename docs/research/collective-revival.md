# Computing by deliberately losing everyone

[Inhibition](collective-admissions.md) has one exceptional
case. A data slot with no live participant erases every
mute. Can this produce cheap programmable transitions
on the **same** bus? No extra contact, guard logic,
host intervention or circuit for detecting silence.

## Prediction before testing

Encode an unknown state x by the singleton {x} of live
parties. Use only data slots. For a nonempty set S
of live parties, take a command with speaker set A
and deletion set D. If A meets S, keep S minus D.
Otherwise keep S. For empty S the next set is always
U, the set of **all** parties. Let f be any function
on N parties and let

    Y = { f(x) | f(x) ≠ x }
    k = size of Y.

Conjecture the exact length is zero for the identity
and **k+2** otherwise, both with no spare label.

1. In any solution each changed input must pass through
   the empty state, since nonempty steps only delete.
   Two inputs with different final states cannot visit
   empty at the same time. After visiting empty it
   takes one slot to reach U and at least one more to
   reach a singleton when N ≥ 2. Allow arbitrary masks,
   tests and per-slot enables in this lower bound.
2. Order the distinct targets y₁,…,yₖ so that if yᵢ
   itself moves, f(yᵢ) occurs **no later than i+1**.
   Try following each forward orbit until it meets
   a fixed point, an old target or itself. Then choose
   any remaining start and repeat.
3. In slot r erase exactly the live singleton inputs
   still scheduled for yᵣ. At the same time restore
   the entire set to yᵣ₋₂ if r ≥ 3. Include in A all
   changed inputs targeting yᵣ. Include yᵣ₋₂ if
   available. D is everything except yᵣ₋₂, or
   everything if r ≤ 2. With no further scheduled
   inputs use just the restoration part. By the
   ordering condition every restored target has
   already had its own chance to leave.
4. Enable just the first k slots by a shared
   Boolean w. Leave the two flush slots enabled
   regardless. When w=0 expect the identity.
   Test a sequence of such transitions without
   intermediate blanks, with the enables supplied
   by independent streams. Different states can
   follow different paths under exactly the same
   commands. At a program boundary a slot with D
   empty can ask whether the final state belongs
   to an arbitrary subset without disturbing it.
   To initialize state x from all live, use one
   slot with A=U and D=U minus {x}.

For a three-cycle a→b→c→a the predicted sequence is

| Input | 1 | 2 | 3 | 4 | 5 |
| --- | --- | --- | --- | --- | --- |
| a | ∅ | U | b | b | b |
| b | b | ∅ | U | c | c |
| c | c | c | ∅ | U | a |

This would let a repeated private veto choose whether
to advance *any* table, even a permutation. Price the
extra width against the single observer's
[phase tables](collective-switches.md) and existing
[feedback compiler](collective-feedback.md). Compare
wall clocks, total device edges, cost of an input edit,
information in private dates and repeated clocked input.
A parallel state representation is expensive. Identify
computations for which it actually buys something.

## Experiments and scope

First try a general proof, an executable compiler
and an independent shortest-path check at small sizes.
Check all transformations up to at least five labels.
Include constants, transpositions, two unrelated cycles,
a tree feeding a cycle, enable changes, and queries
of the initial and resulting state. Check the failure
caused by keeping one permanent live helper. Test
whether more economical encodings can do better.
Charge initialization, masks, repeated votes, flush,
reader and drains in a separate public test.
Reserve one thread for the search, up to 30 minutes,
100 million transitions or modeled guard ticks and
1.9 million live states per partition within the
[existing resources](collective-protocols.md#initial-allocation).
Register the public cases after the host check. Use
fresh tags and preserve any mismatch. These are
digital hypotheses about already available cells.
There is no new layout or analog model.

## Exact minimum, including conditional execution

[Revival.optimal](../../Pinwheel/Collective/RevivalOptimal.lean)
proves the formula and an equal-length identity option
for **every** map into the installed list. The compiler
itself is executable Lean. A repeated Boolean enable
distinguishes the two programs. Private offer and
deletion masks agree. A disabled table starting in
a singleton leaves that singleton in place throughout.

* [Projection](../../Pinwheel/Collective/RevivalLive.lean)
  forgets the detector phase. For a slot the surviving
  bits suffice to recover both the answer and the
  next surviving bits. Two phases of the same live
  set cannot give different final labels.
* [Lower bound](../../Pinwheel/Collective/RevivalLower.lean).
  List the final results of starting **empty** at each
  possible suffix with at least two slots left.
  There are at most length−2 candidates. Every changed
  singleton output must be on that list.
* [Ordering](../../Pinwheel/Collective/RevivalOrder.lean).
  After y, choose f(y) when it still occurs among the
  remaining changed destinations. Delete all copies as
  soon as a destination is taken. The property needed
  at each head y is f(y) absent from the list starting
  two entries later.
* [Commands](../../Pinwheel/Collective/RevivalMask.lean)
  and [overlap](../../Pinwheel/Collective/RevivalReload.lean).
  Each row of the example moves through the same control
  word on a different starting state. Empty always
  revives. A full set always answers the restoration
  request since the destination is installed. A singleton
  being restored in an earlier row can never be among
  the inputs to erase in the same slot.

The proof allows all data commands of the two-mask
language. It assumes singleton input and output.
Explicit reset slots would collapse every input
immediately and enable a two-slot constant map.
One-hot storage, the unit of time and the ban on
reset **inside the competitor word** matter for the
sharp claim. Different encodings remain open.

A different arrangement trades hardware width for
latency. Try [two banks passing an address](collective-handoff.md).
Only the sender of each possible value needs to know
its next destination. The receiver can use a public
codebook.

## A sequence of calls, one bit back

The [language](../../Pinwheel/Collective/RevivalLanguage.lean)
takes an installed address x, a straight-line list
of calls and a final predicate p. Each call has a
table and one enable. Compute S by adding the per-call
costs k+2, with zero for the identity. This sums the
costs of separately programmable calls. If the enables
are known when compiling, composing the functions
first can be cheaper.

[Initialization and read](../../Pinwheel/Collective/RevivalRead.lean)
take two more data slots. Include a final blank and
start both guards per party with S+3 credits. Given
the startup, raw contacts and closing conditions,
[Revival.observe](../../Pinwheel/Collective/RevivalObserve.lean)
proves p of the evaluated result on the actual bus at
t+12(S+1)+4 and gives both completion dates. There
is no test of the stored address by a host between
tables. This proof ends on the data bus. Acquisition
by RX and delivery to the host are separate tests.

### Another observable to check

For any run of N data slots with no external blanks,
participant i pays

    relay hits + detector hits = N + live_i(start) − live_i(end).

The first term in a slot is its old live bit and
the second is one minus its new one. This also
prices losses and recoveries inside a call. Each
changed singleton visits the empty and full states
for exactly one slot each. If there are q parties,
expect a total excess of q−2 relay hits per actual
move above one hit per slot, excluding initialization.
Check how much path information those clocks reveal
and whether the public answer alone must expose it.

[Balance and atAddress](../../Pinwheel/Collective/RevivalBalance.lean)
prove the per-party formula. **The public test can
be omitted for a local decision.** Start with all
live, initialize x, execute the calls, then append
a blank. Read both private clocks. Their charges
sum to N for the addressed party and N+1 everywhere
else. This works even though the final blank returns
everyone to live. There is a real local cost of
timing both falls and decoding the dates. It uses
one fewer public slot than asking the bus for a bit.

## Independent checks queued

The [executable compiler](../../scripts/collective/revival.py)
predicts two private bills and the entire path through a
sequence of calls. Use the [host tests](../../test/test_collective_revival.py)
for all maps through four addresses with each initial
address and both enable values, mixed calls and the
deliberately broken permanently live helper. The
[separate search](../../scripts/collective/revival_search.py)
enumerates simultaneous singleton images under every
raw mask pair by breadth first search through q=4.
At most 16⁴ image tuples and 256 masks at q=4, before
duplicate elimination. Also check every table through
q=6. These fit the existing transition and state limits.

[Pin cases](../../scripts/collective/revival_pins.py)
are proposed for the three-cycle, unnecessary helper,
one three-position enable change, and a sequence of
13 calls with mixed voting and partial mergers.
Check the local balances against **actual stop times**
as well as the one-bit public reply. The service clocks
and releases in a call sequence are planned once.
These cases remain unregistered until the host checks.

### Pin budget

After the independent tests run `revival_cycle
revival_control revival_enable revival_series`
through the source model. Cap the total at
one million chip edges.
Count edges from cold boot through release on
all ports. Use the same inspection and retention
rules as [arbitration](collective-arbitration.md#replay-decision).
Defer RTL and guard-03 runs until the source
scripts, counters and negative controls agree.

## Host results

`revival-test-01` passed all five tests.
`revival-search-01` examined 6,822,288 transitions
at q=4 before it had found all 256 targets, retaining
52,392 different simultaneous images. This independent
search found the predicted minimum on **each** target
through q=4. The direct compiler checks reached q=6.
Minimum lengths from the search and theorem, with
the last two rows checked by constructing the words,
are distributed as follows.

| Addresses | 0 slots | 3 | 4 | 5 | 6 | 7 | 8 |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 0 | 0 | 0 | 0 | 0 | 0 |
| 2 | 1 | 2 | 1 | 0 | 0 | 0 | 0 |
| 3 | 1 | 9 | 15 | 2 | 0 | 0 | 0 |
| 4 | 1 | 28 | 126 | 92 | 9 | 0 | 0 |
| 5 | 1 | 75 | 770 | 1,550 | 685 | 44 | 0 |
| 6 | 1 | 186 | 3,915 | 17,020 | 19,575 | 5,694 | 265 |

The breadth first search stops at the last desired
target. Its visited count is not a claim about all
reachable nonsingleton images. All tables including
the identity use the same one-hot input and output
representation.

## Source result and replay decision

`revival-source-01` passed all nine sessions. Changing
only three positions at one enable port switches the
initial address 0 between 0 and 1, flips the public
reply, and gives the correct private balances. The
paired runs take 1,973 clocks with 15 devices and
163 TX bits. With an ordinary listener added, all
three inputs to the cycle end at the expected
addresses. Adding the permanently live participant
blocks the deliberate revival. The desired one becomes
zero, without a device fault.

The 13-call examples use 28 devices with the extra
listener, 2,893 TX bits and 3,623 elapsed clocks.
Inputs 0 and 6 first coincide after the fourth call.
Both private decoders identify final address 3, even
though the monitored paths initially differ. Neither
path satisfies the final predicate.

Select `revival_cycle revival_control revival_enable
revival_series` for RTL and guard-03 functional replay.
Predict 421,891 edges per model and trace
`03b0627ef9ef45511bd6ec0bf6ce3e7ac5b51fcba9e70ec680f367d8769a68b5`.
Allow 450,000 chip edges per model and regenerated
source comparison. Preserve the failing-helper
control and compare all non-partition fields with
the pilots as in
[arbitration](collective-arbitration.md#replay-decision).

### Digital result

`revival-01` at clean `008a0cde` passed in 207.787
seconds. RTL and guard-03 functional replay matched
the nine sessions and 421,891 edges each with the
predicted trace. Their identical result digest was
`36d0c3e1b649f314140149c9a9137ec3088f22f2f1ebf669f2a86321a66f498b`.
All source-pilot fields matched outside the source
flag and partitioning. This includes the silent
failure when an extra participant always speaks.
The open issue for using absence as an instruction
is the ability to guarantee an empty slot electrically.
These runs check resolved digital levels and fixed
command service.
