# Ranked replies on a shared query

## Question and test

Can the result of a collective comparison determine who speaks
next, including on ties, without any host knowing the scores?
For a query bitmap Q, candidate i holds a bitmap Kᵢ and a payload
Vᵢ. Its score is the number of common ones. The desired reply is
the union of the payloads at the maximum score, then the union at
the next distinct score, and so on. One-hot payloads should recover
the ordered partition of the candidates. A client can ask for fewer
groups. An all-zero payload can be ordinary data, so include a valid
bit if the client needs to distinguish an empty group.

The [variable threshold](collective-protocols.md) already counts
common events. The new hypothesis is that **the end of the count
can change the other counts**. After the input phase continue giving
all counters one hit per period. On finishing, hold the common
query wire low while transmitting a payload on two other wires.
When the query is released the remaining counters can resume from
their current deficits. Equal deficits should finish together.
If the line falls too late the next group can finish early.

Using `cc00cbf7` on the local research branch, first derive the
schedules, cost and failure conditions on paper and check them
against an independent tick model. Prove what the comparison
computes, its transmission costs under explicit input assumptions
and how the pause composes with a second round. Compare with sending
every key to one processor and with broadcasting Q to processors
that can count locally. Charge every data stream, installed image,
START, result and clock. A saving at the reader need not save total
traffic. Characterize the role of the timing assumption separately.

Use the [same runner and guard-03 inputs](collective-protocols.md#replay)
for selected pin checks, after the large five-state replay. For more
than four chips simulate partitions in succession. Verify at every
edge that **all** assumed inputs agree with resolving the recorded
pre-edge outputs of the whole circuit, including the feedback.
Check every public reply and completion. Cover ties, the smallest
and largest scores, adjacent scores, reused programs, a long input,
early and late takeover and a control with the pause removed.
Keep a failing transaction and distinguish it from a wrong answer
with successful host receipts. Start with short cases and budget
up to two million more chip edges for RTL and a smaller gate sample,
subject to the [shared resource limits](collective-protocols.md#initial-allocation).
Stop on unexplained disagreement or resource pressure. No modification
of the core or competition candidate, external systems or publication.

## The last low phase is early enough

Use one sender for Q and one for every Kᵢ. Each candidate also has
one counter with a fixed B-bit payload in its instructions.
A final padding counter and a reader bring the total to 2r+3.
Q and every Kᵢ use one TX bit per coordinate. The first observation
is at 338 from START. Hold each one high for three ticks in every
four. The counter's guard requires both a high key and a high query.
It rearms after four clocks. A zero coordinate has no hit. A
common one gives exactly one hit.

Program n+1+pᵢ hits, with pᵢ a local penalty. After the n
coordinates, release the key and query lines. Define
dᵢ = n−|Q∩Kᵢ|+pᵢ. The counter still needs dᵢ+1 hits.
Let T = 338+4n. In the absence of other replies it would finish
its last test at T+4dᵢ. Now connect the winning counter's output 0
to the query line. It holds this line low from four ticks after
its last test until **5+4B** ticks after it. Every counter with a
larger deficit misses that whole interval. Those finishing together
can all reply. If u(d) distinct smaller deficits occurred, the
winning test for d is at

\[
                     t(d)=T+4d+(4B+1)u(d).
\]

Each payload bit j (zero based) sinks the data line for four
ticks for a one, and releases for a zero. A strobe at t(d)+7+4j
selects the OR of the payloads. The busy interval is created by
one instruction per payload bit. Its first tick is one tick too
late for a following counter with the next score. The last-low
mask on the preceding stream covers the missing tick even while
the program is fetching the pulse. All other counters are
insensitive when a preliminary last-low drive is present.

For Hamming distance hold each input for eight clocks, giving
two hits per joint one, and add |Kᵢ| to the initial count. Now
T = 338+8n and dᵢ = n−|Q|+distance(Q,Kᵢ)+pᵢ. The query-dependent
constant cancels in the order. Neither input is expanded in TX.
The counter owner can set a new penalty at every START.

[RankClock](../../Pinwheel/Collective/RankClock.lean)
connects the four-clock case to the guard and pulse transitions.
[RankPanel](../../Pinwheel/Collective/RankPanel.lean)
derives the recurrence, every strobe and the exact data from
two ticks before through one tick after each strobe.
[RankInput](../../Pinwheel/Collective/RankInput.lean) supplies
the two metrics. Hypotheses include the armed executions,
payload images, input windows and instantaneous shared feedback.
The tests additionally exercise the sentinel that issues padding
strobes after all valid replies, a reader requesting a fixed
number of bits, the actual host uploads and refills. The reader
takes the complement of its RX to read active-low payloads. Choose
B ≤ 62 and request at most 64 bits. Count including padding must
fit 65,535. Reserve a valid bit if a zero payload can occur.

### What it buys

In `rank-source-01/vote.json`, 64 distinct 256-bit keys carry
alternating fixed labels. The query gives a tie at score 64 for
keys 9 and 28. Their OR is one. Changing one query bit gives
key 28 alone score 65, returning zero. The sample moves from
1,799 to 1,795 clocks after the first coordinate. The same 327
installed words on 131 chips were used twice. The scripts took
3,805 clocks per question after separate boots of up to 981
clocks. This includes the late padding, RX acknowledgment and
releases. The two questions and boot cost 1,506 packets across
all ports. The reader exported two bits in all. The local TX
traffic for each question was still **65 × 256 bits**.
A second run used eight one-hot labels on 257-bit keys, changing
queries and penalties and reading 64 bits each time.

The counters use the shared query, data and strobe lines and each
has a private key wire. A second query output tells the sentinel
when the data phase ends. The host ports and common clock are
additional. The algorithm avoids collecting scores and comparing
them on the host. It cannot make the installed labels into fresh
TX payloads without a different construction.

[RankBound](../../Pinwheel/Collective/RankBound.lean) compares two
ordinary one-message schemes for the winning label. Even with the
rival key and Q at the decoder, the candidate must send at least n
bits if it cannot see Q before encoding. Each bit can be probed
by a singleton query and a suitable rival. If Q is known at the
encoder it must distinguish n+1 possible scores and can just send
the score. At n=256 this takes nine bits. A processor at every
candidate with a query broadcast can therefore compute the answer
with much less host traffic to the collector than gathering every
key. Neither lower bound applies to arbitrary interaction. The
wired panel is useful when the scoring, selection, simultaneous
tie reduction and subsequent replies should take place **on the
interface**, with no score messages.

### Attempted displacements

With Q=1111 and keys 0000, 1011, 0011 and 1111 the full reply
should be 0001 0100 0010 1000. Omitting the last-low mask or
delaying its feedback a tick gives 0011 0001 0100 0000. Removing
the hold as well gives 0011 1000 0000 0000. Delaying data three
ticks relative to strobe gives 0000 0010 0001 0100. All commands
can succeed. By contrast, a RELEASE while busy is visibly
refused. A separate six-clock experiment tolerates one tick on
feedback and two on data. This single test does not transfer the
four-clock proof to the longer cell.

```sh
lake --no-cache build Pinwheel.Collective.RankBound
python3.12 -B -m unittest test.test_collective_rank
```

[Ranking and edge models](../../scripts/collective/ranking.py)
are separate from the [pin scripts](../../scripts/collective/rank_pins.py)
`rank`, `rank_controls` and `rank_large`.
[Shah, Mehta and Yim](https://ece.iisc.ac.in/~nextgenwrl/papers/shah_2010_tcom.pdf)
already use timer expiry for distributed selection. The
[Yamanaka et al. circuit](https://neuro.matrix.jp/bis_archive/pub/nano00-yamanaka.pdf#page=5)
uses the time to a threshold to select by Hamming distance.
[Hoare et al.](https://aggregate.org/TechPub/spdp96a.pdf) study
bitwise aggregation and synchronization. Here the same signal
which computes each unknown overlap then pauses the remaining
comparisons. Simultaneous transmissions intentionally express a
set union. No priority or novelty claim is needed for the
individual mechanisms.
