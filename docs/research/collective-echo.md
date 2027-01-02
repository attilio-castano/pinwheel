# A vote that votes again

[The question and first design](collective-showcase.md).
Keep both banks, the pull-ups, the clock and
the seven devices. Can we run **one image** on
all of them? An input should change only START.
A later transaction should be able to use the
same resident program with different votes.

## The program

```python
vote = Cell(low_cycles=L, last_low_enabled=1, last_high_enabled=1)
keep = Cell(low_cycles=L, low_enabled=1, high_enabled=1)
image = lower([
    Instruction("stream", vote, Guard(3, 0, WaitLimit.misses(1))),
    Instruction("pulse", keep),
    Instruction("halt"),
])
count = 1 if proposal else 2
```

The stream sinks its own bank only on the last
cell. A yes starts there. A no reaches that
cell only if the first test succeeds. No TX or
RX bits. A bank is low if **any** connected
participant sinks. Each device tests both
banks at once. As before, no is a deliberate
timeout and yes is successful termination. Read
the retained outcome after the deadline.

**Why the extra pulse?** A first success commits
the group to yes. Yet some devices still have
one test left. The fault that helped create
yes may now withdraw. Devices that voted yes
need to help the others through the second
test. Hold the line even after the final cell.

| Pre-edge state measured from START acceptance | Edge | L = 8 |
| --- | ---: | ---: |
| First drive | 2 | 2 |
| Read the original proposals | L+1 | 9 |
| A failed first test has terminated all honest programs | L+4 | 12 |
| After success even the original no voters now sink | L+6 | 14 |
| Second contact | 2L+4 | 20 |
| After success the original yes voters have completed | 2L+9 | 25 |
| After success the original no voters have completed | 3L+12 | 36 |

## What changed mathematically

At the first contact, disagreement among the
honest proposals is possible. Each receiver must
see the same effective contribution from a faulty
driver. Honest drivers need only settle by that
time. The skew budget on them is L−1 ticks.

At any contact in **[L+6, 2L+4]**, every honest
driver is now offering the **first result**.
A timeout has released all honest outputs. On
success everyone sinks, even a former no voter.
The scope of a fault has changed. **Even if
different receivers now see different adversarial
actions**, unanimity on the honest drives forces
the original result at every receiver. At the
second sample, the honest propagation budget
is L−2. A new listener with no connection from
its outputs to either bank can take the same
decision using the original two-word guard,
with LOW length 2L+3 where encodable. It can
learn it before the last voter completes.

This is a way to compose the interactions.
Provide a drive interval, the code at that
interval and a bound on fault influence. For
each receiver put its sampled contacts inside
that interval. The first round produces a
constant code across honest senders. The next
round can use the weaker contact contract.
There is no host interpretation of the bit.

## The sharp edge

L = 1 is legal in the two-word program. In
**this** shared image the second contact then
comes **before** the returning no voters drive.
Let 1–3 say yes and 5–7 say no. Fault 4 sinks
only on edge 2. Both banks are low on 2. On
6 the no voters are still at the boundary,
B is high again, and they time out. The yes
voters never test a second time. Devices 1 and
5 keep opposite decisions. No skew required.

[Short.split](../../Pinwheel/Collective/SevenEchoShort.lean)
proves this trace. [Trial.resident](../../Pinwheel/Collective/SevenEchoClosed.lean)
proves agreement, honest unanimity, the drive
window and retention for every L from **2 to
256**, with any single fault. It closes the
loop on ideal honest wires and permits arbitrary
receiver-specific faulty values except at the
first contact. [Linked.finish](../../Pinwheel/Collective/SevenEchoGroup.lean)
takes more general contact times. [Window.listener](../../Pinwheel/Collective/SevenEchoWindow.lean)
connects the drive guarantee to an independent
Ready receiver. The three words at L = 8 are
proved in [SevenEcho](../../Pinwheel/Collective/SevenEcho.lean).
Follow the [two stream cases](../../Pinwheel/Collective/SevenEchoTest.lean)
and [publication interval](../../Pinwheel/Collective/SevenEchoTail.lean)
to see where the timing comes from.

Local `show-proof-08..14`. Standard axioms.
These statements start at the Ready step
boundary with the program installed. They do
not bound the time for a physical wire to
settle. The fixed quad script on the short
path also constrains L so that the host is
still idle at the deadline.

## Pin comparison

Follow the [recorded plan](collective-showcase.md#a-second-question-while-those-checks-run).
Spend up to 500,000 chip edges per model for
pilots. Check the first withdrawal and second
contact explicitly. Require both status reads
to agree and charge them separately. Compare
success and failure cases on the **same**
resident program. Test an additional output-
disconnected listener, per-receiver fault
delay and the first tap beyond the honest
budget. Follow up with a bounded comparison
of the best examples on the verified gate
inputs. Keep the original program and all
negative controls.

### Pilot receipts

The direct connected RTL runs in `show-echo-01`
include seven devices using the same image
through five rounds. The decisions alternate
1, 0, 1, 0, 1 under a fixed schedule. A
second series adds the listener. Device 4
is faulty. In the short case, 1–3 store yes
by 11 and 5–7 store no by 9. At L = 2, they
all store yes. Removing the pulse
row at L = 8 also breaks agreement.

[The checked examples](../../scripts/collective/echo.py)
in `show-echo-02` all include an eighth,
output-disconnected listener. 12 rounds and
147,632 chip edges. Delay the honest taps by
six ticks. The second test succeeds at 20
and the listener stores yes by 25. Seven
ticks instead and that test falls just before
the new honest B drives arrive. The three
honest B voters store no, as does the listener.
Finally delay only the faulty tap to 7. In
the last experiment, everyone sees B high at
the first test. At the second, 7 sees B low
and the others B high. Everyone still learns
no. This changes the faulty action visible
on a pin, without changing the decision.

`show-unit-02` passed eight portable tests.
After sharing the wire and readback code,
all eleven original RTL cases still give
byte-identical stimuli and observations
(`show-direct-06` versus `02`).

Repeat `python3.12 -B scripts/check-seven.py --echo --tag FRESH`
with the verified guard-03 inputs. Require the
pilot RTL report and direct gate results on
the common topology to match, including
controls. Eight rounds, 92,536 gate chip
edges inside the [coverage budget](collective-showcase.md#coverage-experiment).
Keep the delay variants on RTL. No electrical
test. Preserve all attempts.

### Result and cost

At clean `d855f11e`, `show-echo-03` passed in
277.332 seconds. All four RTL reports are
byte-identical to the pilot. The digest of
`rtl/results.json` is
`c398c5ad1456c434d7861e2a0923e86526f525c4edaa644dc923e4756f63b9ea`.
The eight connected guard-03 rounds reproduce
the public RTL histories, **including the
splits**. Local logs, stimuli, models, responses
and `passed.json` under the attempt. Functional
gates. Delays are digital RTL experiments only.

| Program | 64-bit rows written | Cold commands | Cold wall | Per round |
| --- | ---: | ---: | ---: | ---: |
| Two words, seven voters | 14 | 21 | 736 | 6,902 |
| Three words, seven voters | 21 | 28 | 981 | 6,902 |
| Same + silent listener | 23 | 31 | 981 | 7,888 |

One WRITE per row and one COMMIT per device,
245 port clocks each. Cold wall includes one
reset and assumes a separate host port per chip.
Each round adds **986** clocks on each port.
The last column adds them across ports. It
includes START, two accepted status inspections
and RELEASE. A decision only needs the **request**
of START. Acceptance is at tick 90. Chip select
is inactive over ticks 89 through 139. The
clock and MOSI of that port stay low throughout
this interval. This is why even the three-word
experiment stops at L = 12 in this script.
Resume the host to inspect, clear and reuse.

With fixed proposals the two-word programs
can also stay resident. With changed proposals
those chips must change images or use a
different mechanism. Repeating the full
two-word upload on just **three** changed
voters costs nine commands versus the seven
extra upfront for the shared image. Both
comparisons use the simple loader here.
Rewriting one row per changed chip plus COMMIT
would change the break-even point to **four**.
The shared program spends more time deciding
and one tick of propagation tolerance on the
second contact. It allows the same hardware
and software to listen on both sides of the
agreement, and reuses the wires to tell a new
device what happened. A trusted host with all
proposals could just compute a bit, outside the
challenge model. Neither construction gives a
reliable result through arbitrary analog skew.

[Which voters need a pulse?](collective-aperture.md#the-price-of-a-second-use)
Separating agreement from reusing the answer
saves three of the seven pulses. Keeping all
seven gives one program and the same wall time.
