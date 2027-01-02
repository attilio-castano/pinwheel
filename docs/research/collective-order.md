# A three-way comparator with three clocks per bit

Part of the [collective protocol study](collective-protocols.md).
Use the [same four-chip wiring](collective-comparison.md#how-a-mismatch-persists).
Give each sender one private unsigned word, most significant bit first.
The reader returns two bits. For the shortest closing pulse the first
is equality and the second is strict order.

| A compared to B | Example | Reader returns |
| --- | --- | --- |
| Less | 01111111 and 10000000 | 01 |
| Equal | 10100101 and 10100101 | 10 |
| Greater | 10000000 and 01111111 | 00 |

There is no change of image between outcomes. A and B each have four
instructions, C has two and D has three. The tested length range is
1 to 64 with no TX stall. The reader START count is two. All data
and responses use the existing public quad host interface.

## Where the two bits come from

Use the first raw GO sample as clock zero. Let E = 5 + 3n for n data
bits. The table gives (X,Y) before the latch interferes.

| Time | X,Y | Purpose |
| --- | --- | --- |
| 0–3 | 00 | Hold both lines low at launch |
| 4 | 11 | Initial boundary |
| 5 + 3i | A[i],B[i] | Offer a bit pair for one clock |
| 6 + 3i | 00 | Blank both wires |
| 7 + 3i | 11 | Release both wires |
| E, E + 1 | 01 | Request a read on a tie |
| E + 2 through E + 5 | 10 | Trigger the latch on a tie |
| E + 6 | 01 | Last tick of the pulse |
| E + 7 onward | 00 | Both senders idle |

C watches for 10. If it first sees 10 at c, it pulls X low starting
at c + 6. D watches for 01. If it sees 01 at d, it samples X at d + 4
and d + 8. It stops on edge d + 12. Both use the same two-stage
samplers as in the [four-clock comparison](collective-comparison.md).

**A < B.** D fires on the first difference. Four clocks later it
samples the blank after the next pair. Eight clocks later it samples
a boundary. If the difference is near the end, the closing pulse puts
the same values at those offsets. C can first fire three clocks after
D, so it cannot pull down X before the second sample.

**A > B.** C fires on the first difference. The earliest possible
reader trigger is three clocks later. Its first sample is at least
seven clocks after C fired. Both samples have X low.

**A = B.** D fires at E, C at E + 2. The first sample is high at
E + 4 and the second is low at E + 8. The closing pulse also ensures
that both waits can terminate regardless of the data.

This gives an exact timing window in this digital model. Calling the
delay from C's raw match to its low output T, a difference in each
direction in adjacent slots requires 3 + T > 8 and T ≤ 3 + 4.
Both T = 6 and T = 7 work. With T = 5 the test 01 against 10 comes
back greater. With T = 8 the test 1 against 0 comes back equal.
The host receives normal successful completion in both failures.

## What was searched

[The synthesizer](../../scripts/collective/synthesis.py) uses three
clocks per transmitted bit, the minimum for this stream. Each cell
has at least one low clock, one high clock and one boundary. The
programs of both senders are identical. Each uses the launch wait,
a stream without inversion or final overrides, a single pulse and HALT.
Output zero conveys the private bit in enable mode. Outputs one and
two may blank either wire in each phase. The boundary uses the low
mask. An enabled output always sinks. The senders hold 00 in idle.
C and D have the guards and roles above. Vary the high duration of
C, both durations of D, and both phases of the closing pulse including
their output values. There is no alternative host decoding per input.

Ask for a distinct fixed two-bit word for each order and all four
machines finished by E + 12, for every nonempty equal-length pair
of inputs. The following reductions account for the finite search.

1. Both detectors must stay armed through an equal prefix. Suppose
   one fires before the end of the single equal bit 00 or 11. It
   would finish by clock 20 on that input. Extending with more
   equal bits preserves that match and its fixed completion time.
   A completed D cannot distinguish two final different answers.
   A completed C permanently suppresses X, so a later change to A
   alone becomes invisible. Even eight bits suffice for this
   contradiction. The same argument rules out an early launch trigger.
2. On equality, neither can trigger before E. C's high duration f
   gives completion at c + f + 3, so f ≤ 9. With D's low and high
   durations r and h, D completes at d + 2r + 2h + 6.
   Hence r + h ≤ 3. The pulse occupies u + v + 2 clocks for positive
   durations u and v. It needs u + v ≤ 11 for the last sender to
   halt on time.
3. There are eight low masks and four distinct high masks after TX
   overwrites output zero. Two arbitrary wired levels in each pulse
   phase give 16 choices. Before excluding early detections there are
   32 × 9 × 3 × 55 × 16 = 760,320 parameter tuples.
4. For each body, close a graph under all four next bit pairs. Store
   the order so far, time remaining to clamp X, time remaining to the
   next sample, and any bits already recorded. Terminate every reachable
   nonempty prefix with each pulse. The table must be consistent,
   injective and live. This checks arbitrarily long ideal messages.
   Actual devices have bounded operands and queues.

The search returns 14 choices. All use data, blank, release in that
order, r = 2, h = 1 and a pulse with u = 1, v from 4 through 10,
levels 01 then 10. The flag high duration is 2 or 3. The shortest
pulse gives the table above. For f = 3 and v ≥ 7 the tie code is 11,
so the returned bits are equality and non-strict order. The search
found no solution finishing earlier than E + 12 in this family.
The [public-pin programs](../../scripts/collective/order.py) exercise
the shortest pulse with both feasible delays and both timing failures.

## Checks and limits

```sh
python3.12 -B scripts/collective/synthesis.py
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag order-example \
    --suite trichotomy --suite clamp_controls
```

The selected machine has 15 reachable states at nonempty prefix
boundaries including the reference order. A separate first-occurrence
model checks all ordered pairs of bytes. The pin test checks selected
frames, their wire traces, halt times and decoded responses.

At eight bits the latest reader halt is 41 clocks from GO. Senders
finish by 35 and the latch by 36. The serialized host transaction
still takes 4,425 clocks after installation. This measures what the
protocol can express with local inputs. If one host already has both
words, the simple baseline is to compare them there.

The one-clock data aperture is a real constraint. This analysis makes
no electrical or independent-clock guarantee. The cold-start proof
for the four-clock binary reader uses a different set of words.

## Exact clamp window

[`Order.window`](../../Pinwheel/Collective/Window.lean) proves both
directions for the selected shortest pulse and two-bit code. In the
raw waveform model the clamp delay is correct for all nonempty
operands up to 64 bits exactly when it is 6 or 7. The sufficient
direction in `Order.result` holds at every equal list length and
includes both detection deadlines. `feedback` accounts for the latch
seeing its own output. `total` establishes both triggers without
assuming a correct answer.

```sh
lake --no-cache build Pinwheel.Collective.Window
```

## Why the reader needs twelve clocks

[`Deadline.bound`](../../Pinwheel/Collective/Deadline.lean) only needs
three two-bit tests and allows an arbitrary common closing waveform.
In each of the two active phases of the frame either pass the pair or
blank both wires. Use a fixed equal-level boundary. These are the
masks that avoid premature triggers on equal prefixes.

Some phase must pass the pair, or even 00 against 00 and 00 against
10 are indistinguishable. Compare 00 against 10 and 01 against 11.
In both cases the left operand is smaller, so both returned words must
match. D triggers at the first exposed pair in both. With r = 1 it
samples three clocks later at that same phase in the next cell.
The first result bit would differ. C cannot have fired yet. This
forces r ≥ 2. On the equal test D is still waiting at E and h ≥ 1,
so its last edge is at least E + 2r + 2h + 6 ≥ E + 12.
The bound concerns the two-sample, fixed-code reader, with the timing
assumptions above. A different topology or output contract could
have a different deadline.
