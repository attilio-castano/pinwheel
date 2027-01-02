# One permission per tap in both directions

Question opened at `28285d4a`. In the
[relation study](collective-relations.md#exact-cost-on-the-rings),
60 taps consume 120 private bit streams per owner.
Half of the streams are always resting. The kernel proof
shows we can pack the two directions into one bit.
Can the present unmodified two-word hardware execute
**that** program, also at eight clocks per entry?

## Proposed schedule

Keep widths, input tables, public rotating address
schedule, blank, independent ports, owner count and
decision task fixed. Discard the requirement for a
separate trace of every intermediate vector as a result.
Check those vectors as a diagnostic. Each owner should
receive the final decision. Use even depth first.

Stagger the A and B rotations. At t=352+8j consult A,
at t+4 consult B. A positive rotation of the data means
that an occupied position i sets position i−1 in the
same bank one period later. Only the current sending
bank suppresses this on the last step of its crossing.
A transfer in the forward direction should enter B[b]
at t+4 **before** the B rotation. A reverse transfer
should enter A[a−1] for the next A rotation. At the other
bank's strobe every signal on the source bank must have
expired. In particular, at a turn we must avoid feeding
back a stale positive. A passive wired union of spare
outputs should tell everyone if A is nonempty one
clock after the A strobe of the final blank.

Try these guard cells. Times are raw input clocks.
A match at u with low L and high H should give a pulse
from u+3+H for L+1 clocks and rearm at u+L+H+2.
The last pulse has length one and returns to idle.

| Role | L | H | Test | During pulse | While waiting |
|---|---:|---:|---|---|---|
| rotation | 2 | 4 | low, high | sink | release |
| bridge | 1 | 1 | low, high | sink | release |
| direction marker | 1 | 1 | high, high | sink | release |
| permit timing | 1 | 1 | low, high | release | sink |

* Use two public duplex transmitters for rotations,
  and two to run the direction markers eight clocks
  ahead of the intended permits. Short each public
  strobe to its own data. OR both marker sink pulses
  on the timing input. One timing cell can gate
  three separate permission nets.
* On each permit net tie a distinct timing output to
  one data output per owner. Launch the **packed** bit
  for clocks t−1 through t+5. The same resolved bit
  goes to both directional bridges. Open the gate at
  t,t+1 or t+4,t+5. At the turn the gap may shrink
  to just two clocks. Keep both controls public.
* Use a final blank with all private bits zero. Begin
  clamping after the last return and force release
  of every permit. Allocate N−d/2+1 credits for each
  rotation and N/2+1 per bridge for d crossings in
  N steps. Predict the observations for each individual
  completion including an empty starting set.
  Initially assume no wire lag. Find failures outside
  the window, especially at handoff and clearing.

## Evidence and budget

Before digital replay compare to independent products
and to the original simultaneous machine on exhaustive
small and directed large examples, including exact
enables on every pre-edge, RX packets and last BUSY
clocks. Require identical programs and launch costs
across a pair separated by one private bit. Predict
**308 chips, 12,028 TX bits** for the two-owner,
24-crossing 15 by 16 decision, versus 404 chips,
23,474 bits with both directions wired separately.
Count the boot, final blank, clearing and all host
transactions through release. Also report when the
decision becomes visible and the limits lost by folding.

Keep to one active simulation/search, at most two million
live cases in any partition and two million simultaneous
source chip edges for the first panel. Use fresh local
names under `build/collective/`. Choose the RTL and
frozen functional gate panel here after checking the
prediction. The candidate and physical assumptions stay
unchanged.

### Stronger observation test

Before the first run, try retaining the vectors too.
On a data transmitter the output spans seven clocks
regardless of how the low and high durations divide them.
That division moves the RX sample. Predict that 5+2
reads A at t+1 and 1+6 reads B at t−3 (the previous
step's B including new arrivals). Watch A[a−1] or B[b]
accordingly. During a forward crossing, a B entry before
rotation is the same one that the simultaneous model reads
one position back afterward. Use the latter model's last
possible writes. On the 60-tap board just 15 A positions
and 4 B positions are needed at each owner. Reserve a
further input for the union. Try recovering all 24 result
vectors **at each owner** through spare RX in the same
124 transmitted words.

## Which paths does the phase change introduce?

[Step](../../Pinwheel/Collective/FoldStep.lean) models the
two instants. Assume the assignments and windows above.
B first gains the new arrivals from A. The return tests
can see all of these additions. Only then is B rotated.
For one step, equality with simultaneous rotation on
**every** pair of initial sets holds exactly when

1. Every enabled forward link implies the B rotation
   is enabled.
2. Whenever a forward and a reverse link are both enabled
   at the same B position, their A positions agree **and**
   the A rotation is enabled.

Necessity follows by lighting a single A with B empty.
Sufficiency follows by splitting each arrival according
to whether it came from the old B or a fresh forward
write. In the latter case the desired A rotation is
already carrying that same value. This includes the
failure of an immediate self-return on an erasing step.

[Product](../../Pinwheel/Collective/FoldProduct.lean)
proves that every compiled schedule meets these tests.
Independent packed streams are ANDed **before** direction
is restored from the public schedule. Sequential use of
those permits implements every simultaneous product in
the relation study. This is a statement about the two
instants and their information flow. The new guard
durations and clocks are separate.

What if this extra path is itself useful? Try using the
same grant twice, with negative feedback, to
[compute closure systems](collective-closures.md).

## First results and the timing limit

All three short source cases passed. So did both
large examples. A previous readout that kept a stale
partial vector at 3×2 was caught by generated tests.
A later tap without RX now invalidates any older reading
at the same address. The decision remains independent
of the vector decoder. The tested packed panel has
enough receivers on **each** owner's 60 transmitters
for both the final bit and every intermediate vector.

| Same 24 tables per owner | Separate | Shared |
|---|---:|---:|
| Steps plus blank | 97 | 97 |
| Variable bits per owner | 5,760 | 5,760 |
| TX, including public | 242 | 124 |
| TX bits, including fixed | 23,474 | 12,028 |
| Chips and independent ports | 404 | 308 |
| Passive nets | 154 | 97 |
| Host frames including cold load | 3,472 | 2,284 |
| Zero-based cold edge of final RX input | 1,845 | 1,857 |
| Clocks through host release | 2,779 | 2,791 |

The 308 include 124 duplex, 31 rotation, 120 bridge,
2 marker, 20 permit timing and 11 unguarded clamp
devices. The last command frame begins eight clocks
after the common clamp duration. The displayed RX
edge locates the sample for the ledger, before packet
export. All receiver data, including the blank, are
exported during the session.

The tighter design has a sharp weakness. With 1×1
rings, four successive unrestricted crossings and a
live seed, the earliest any guarded bridge can respond
is four ticks after its raw input. A single tick of
state delay loses the first write at B. A two-clock
return delay leaves the transfers correct and reports
failure. A one-clock shift of both private drivers
preserves the answer but moves the bridge drain by one.
The three source controls reproduce each effect. In
particular no claim of comparable wire margins follows
from the smaller device count.

### Try paying explicitly for margin

Let the half-period be u≥4. Keep the same grants,
readouts and ports. Put B at t+u. Use rotation L=u−2,
H=u and bridge L=u−3, H=1. Leave markers and the permit
timing at 1,1. Start a data bit at t−u+3. The A readers
use L=u+1 and the B readers L=1. For u>4 put just the
undelayed leader low in the final blank while followers
transmit one. Predict state lookback u−4, follower lag
u−3 and private RX lag u−3, all inclusive. Check the
public RX times separately. For all durations compare
the exact drain and every returned bit.

Keep the model, timings of the nominal case and original
eight reference hashes. Allow a further 350,000 source
chip edges for slower positive and negative controls,
including at least one nontrivial round trip with full
readout. No change to the electrical design or headline
examples. Require both angle cases where a delayed bit
lands just on the needed edge and crosses it by one.

### Timing results and proposed replay

The phase compiler now handles u from 4 through 8.
At u>4 only the first driver on a grant has to release
the last zero without lag. Keep the private receivers.
Disconnect RX on the four public control streams in
the wider probes since their capture offsets change.
Use a separate pin copy of each arrival for the union
and check that no drivers join different passive nets.
Start the cold gates earlier at u≥6. Otherwise the
first B sample with maximal lag may see a startup pulse.
A generated test caught that case at u=6.

Positive source probes passed at u=5,7,8. At u=8 in
the one-position example, follower string `1101`
should deny a route and does so at 4/5/5 (state/extra
permission/private read lag). At 4/6/5 the answer changes
to yes. For `1111` the true answer is yes. At 5/5/5
the return is lost and at 4/5/6 only the observation
fails. All three failures were reproduced exactly.
The rotations, leader clocks, markers, permit timing
and clamp connections themselves have zero lag in
these probes. They do not establish an asynchronous
or physical tolerance.

Take `turnaround`, `turn_controls`, `turn_margin`,
`turn_large` to RTL and guard-03 functional gates.
Allow 2.3 million chip edges per model, one main
experiment and at most four simulator processes. Expect
all 15 reference hashes and 2,265,234 edges per model.
Require the eight earlier source cases to remain byte
identical after parameterizing the period and extracting
[the guard waveform checker](../../scripts/collective/guard_array.py).
The [logical compiler](../../scripts/collective/turnaround.py)
and [pin experiment](../../scripts/collective/turn_pins.py)
remain independent of the path product oracle.

## Replay decision

At `65828b91`, `turn-01` passed with identical RTL and
guard-03 functional gate suite bytes. All 15 source
session digests reproduced. The eight original sessions
including the two 308-chip programs survived the
timing generalization. There were 2,265,234 chip edges
per model. [Receipt](journal.md#direction-replay-december-30).

Keep the packed permission design for this board. In
both large sessions every crossing result was recovered
at both owners. The no-path case and the path after one
private change were distinguished after checking all
quad traffic. The late controls also produced their
predicted incorrect results. The verdict refers to the
specified traces and timing patterns. A different table
geometry requires a fresh coverage check for all desired
readouts. These are functional comparisons with digital
inputs and no physical timing qualification.
