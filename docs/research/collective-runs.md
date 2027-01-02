# Counting every useful window without transmitting a window list

## A cheaper test

[Counting runs with two guard weights](collective-weights.md)
suggests a simpler question. Can a guarded stream make a delayed
copy of the very thing it counts? Use a single data wire D whose
high pulses indicate everyone is available. Add a chain of L
identical guards, each listening to D and to the preceding guard.
Test the number of *overlapping* usable windows of every length
1 to L. Try to read the counts solely from their final BUSY edges.

Work from `ee7515a4`, in the [same allocation](collective-protocols.md#initial-allocation).
Use one four-clock TX cell per slot on each owner and one fixed
stream per listener. No synthesized arithmetic or change to the
entry. Compare time with the [intersection count](collective-intersection.md)
repeated for locally eroded bitmaps, a central scan and a serial
interactive binary conversation. Charge all ports, command bytes,
wires and the final drain. First check the model and Lean source
before allocating up to half a million more RTL chip edges plus
a small gate sample. Challenge the bit boundary, launch, skew and
last budget. Stop on unexplained divergence or host pressure.

## Hypothesis

Combine each sender's TX enable with a fixed sink to shape joint
ones as 1100 in raw time and all other slots as 0000. Use a guard
with low and high durations both one. Each hit should produce a
release **four clocks later**, for just two clocks. The release
is the same shape as an input one. Demand a high on both D and
the preceding release to obtain a window longer by one.

End with one forced zero and then idle high. Let T be the first
permanent high. With k data slots give listener i exactly k−i+2
matches, one more than the largest possible count hᵢ. The remaining
matches should fire every four clocks, starting at T+4(i−1).
If so, all the results have the same time origin

\[
                   t_i = T + 4(k+1) - 4 h_i.
\]

Check whether this persists through the last fetch. It would make
differences between successive completions a count of runs of
length at least i. A second difference would count those of
exactly length i. No participant need know the joint input in
order to prepare its stream or schedule any host request.

## Four-clock result

It works at exact alignment. [PulseFilter](../../Pinwheel/Collective/PulseFilter.lean)
and [FilterSeries](../../Pinwheel/Collective/FilterSeries.lean)
derive the retiming, first eligible hits, completion and final release
from the step semantics of the unchanged guard. The guard sees a
two-tick high at t, uses it at t+2, and releases at t+4 and t+5.
On the final match it halts with the output released. The input can
still be high at t+1 without a second match.

[FilterChain.Launch.measure](../../Pinwheel/Collective/FilterChain.lean)
(in namespace `Filter`) proves the common-origin formula for arbitrary
depth up to k. Each stage sees the marker of a success at its
predecessor exactly one position later. At the end, the permanent high
advances one stage every four clocks. After a guard finishes, its idle
release lets its successors finish. Hypotheses include the D waveform,
connected inputs, armed guards with their counts, initial output levels
and no restart through the common deadline. The theorem starts at the
first data slot. [Windows](../../Pinwheel/Collective/Windows.lean)
proves the interpretation of every length and both finite differences.
Index d in Lean counts windows of length d+1.

[The source tests](../../scripts/collective/run_pins.py) check the
rest of the session. Drive pins 0 and 1 of each sender to D. Its
words are `0x80400c00801` and halt. The sink on pin 1 masks the
low phase, leaving two high clocks for a one. Connect D to input 0
of every guard. Input 1 sees the preceding guard's output 0, or a
pull-up for the first. Each uses `0x403c000010000001` and halt.
Start the senders together, the guards 128 clocks later. Stream
the k bits followed by zero. First data is at 339, T at 342+4k.
Use 1 ≤ L ≤ k ≤ 65,534. Observe the L BUSY outputs with a common
clock. All host requests are fixed before the first launch.

In the simultaneous Lean pin run `runs-source-01` on the sources
committed at `8385f6fd`, D carries the joint sequence 1110101.
The five guards stop at 382, 394, 398, 402 and 402. From the common
reference 402 this gives 5, 2, 1, 0 and 0 windows. The first
differences give 3, 1, 1 and 0 runs of at least the corresponding
lengths. The second differences count two isolated slots and one
run of three. The arithmetic tests include all nonempty binary
strings of length up to ten.

Ten owners and sixteen guards used 422 packets over two launches
plus setup. The owners used 704 data bits each per launch. Nine veto
different sets of early slots. One moves a single veto from the left
of a block to its middle. At the same total of sixteen, h₈ falls from
nine to two and h₁₆ from one to zero. Both launches use 6,224 clocks,
13,184 including the 736-clock shared cold installation. This charges
all four-clock refills and the release on each separate port.

Keep the controls. A one-clock interstage delay makes the times
382, 395, 404, 405 and 406. Omitting the zero gives 379, 387,
391, 395 and 395. But a 249-clock start offset silently reads
4, 1, 0, 0, 0. Reducing each count by one reads 6, 3, 2, 1, 1.
The last two errors pass the individual range and divisibility
checks. These are digital experiments. There is no claim of
pin timing, electrical fanout or clock distribution on a board.

## Can local time differences remove accumulated skew?

Work from `8385f6fd` with up to 400,000 additional RTL chip edges
and one small gate sample after the existing simulation. Leave the
controller and the candidate fixed. First test the timing model
against every short string, adverse paths and the previous control.
Test fixed delays at the public pins, varying delays independently
in a raw schedule and formalize the bounds. Try a link two ticks
late. Stop on unexplained discrepancies or resource pressure.

Keep both high times. Increase the sender's low phase and the
guard's low phase by one tick. Give **every** guard k+1 matches.
This is deliberate. Each stage now has at least as many matches to
spend after the data as the previous stage. It can see every last
release. With one common timebase and each link independently
varying between zero and one tick, test whether successive BUSY
falls differ by four or five plus five times the number of runs of
at least the corresponding length. In that case a single local
division would remove all inherited timing error.

### Result and repair

Use low 1 and high **3** on the transmitter. The tentative 2+2
split above was wrong. With the ordinary final TX and halt, D goes
permanently high at **T = 343+5k**, a tick earlier than predicted.
With a delayed path the last data pulse could still be visible to
the next stage at T. It could then count a window across the delimiter.
The extra high clock moves the last transmission earlier within the
period and preserves this T. The masked low keeps D quiet elsewhere.

Use `0x80400c01001` on every sender and `0x403c000010000009`
on every listener, followed in each case by halt. Both programs use
k+1 credits. The sender supplies k data bits and a final zero. The
guard uses low 2, high 1. Keep the previous starts, taps and idle
levels. Given post-edge completion times t₁ to tₗ, decode

\[
 h_1=\left\lfloor\frac{T+5k+5-t_1}{5}\right\rfloor,
 \qquad
 h_i-h_{i+1}=\left\lfloor\frac{t_{i+1}-t_i-4}{5}\right\rfloor.
\]

Each division has remainder zero or one. Time each BUSY fall on
the common clock. No estimate of the preceding path delays enters
either formula. A fixed delay of one per link across 16 listeners
could otherwise lose three whole units.

[RelativeSend](../../Pinwheel/Collective/RelativeSend.lean)
and [RelativeData](../../Pinwheel/Collective/RelativeData.lean)
allow a choice of the current or previous level at **each tick**
on every source path and every link. Each owner contributes a
single local release waveform. The receiver takes the AND of the
sampled waveforms. A joint one is high at offset 1 and can only
be high at offsets 0 through 3. The greedy guard always fires at
offset 0 or 1 on an eligible window. It releases at hit+4 through
hit+6. Its successor therefore has the same guaranteed sample at
offset 1 of the next slot. The last such release, after delay,
ends no later than T−1.

[RelativeDrain](../../Pinwheel/Collective/RelativeDrain.lean)
shows why the accumulated error disappears. At the end the
successor still owes at least as many hits as its predecessor.
It follows each of the predecessor's drain hits by four or five
clocks, including the last one. The last release is permanent, so
each *additional* hit costs exactly five. The extra hits number
hᵢ−hᵢ₊₁. Only the last link's residual delay enters the difference.
[RelativeChain](../../Pinwheel/Collective/RelativeChain.lean)
proves both formulas and tᵢ ≤ T+5k+5i−5hᵢ for arbitrary depth,
using zero-based indices in Lean. At this layer the waveform,
greedy timing and release rules are hypotheses. See the four-clock
theorem above for a separate connection to execution histories.

### Replay and cost

The [raw tests](../../test/test_collective_relative.py) exercise
all 126 nonempty strings through length six with both link delays,
then change delays at each sample. The [pin tests](../../scripts/collective/relative_pins.py)
use static digital paths. In `relative-source-02` the six
1,023-bit rows give the following example.

| Length | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Stop | 7503 | 8138 | 8592 | 9002 | 9306 | 9576 | 9825 | 10040 |
| Windows | 615 | 489 | 399 | 318 | 258 | 205 | 156 | 114 |
| **Length** | **9** | **10** | **11** | **12** | **13** | **14** | **15** | **16** |
| Stop | 10189 | 10294 | 10388 | 10478 | 10562 | 10637 | 10641 | 10646 |
| Windows | 85 | 65 | 47 | 30 | 14 | 0 | 0 | 0 |

There are 126 separate intervals of simultaneous availability.
Thirty-six last just one slot, 14 last thirteen and none are longer.
A zero at length 14 certifies the maximum. In general, if the
longest observed length has a nonzero count, the full histogram
may remain undetermined.

Both negative controls have apparently legal residues. With 2+2
the short 1110101 example can yield 393, 408, 417, hence 5, 3, 2
instead of 5, 2, 1. With the repair, a single source two ticks late
at stage two changes 0011000 from 2, 1, 0 to 2, 0, 0. These are
digital limits. There is no claim about a physical network, the
skew between the two local output taps of a single owner, clock
drift, independent BUSY sampling delays or electrical settling.

Both designs cost r+L chips with independent host ports, D and L−1
forward links, and timers for L outputs. Cold packet count is
r(5+⌈(k+1)/64⌉)+5L. The four-clock deadline through RELEASE is
1,328+8k, the five-clock deadline 1,325+10k+5L. They include
736 clocks to install every program concurrently. At k=1,023,
L=16 the second design cost 206 packets and **11,635 clocks**.

* A local preprocessing alternative takes the AND of each owner's
  consecutive bits for each desired length. Running the
  [duration protocol](collective-intersection.md) once per length
  on these rows, reusing the installed images, budgets
  736 + ∑ᵢ (245 + max(245+248⌈mᵢ/64⌉,338+6mᵢ)) with
  mᵢ=k−i+1. That gives 107,552 clocks and 16,248 TX bits per owner.
  It needs only r chips. The chain uses 1,024 TX bits per owner.
* A processor sampling D at each guaranteed center can compute
  every answer in one pass with a run counter and histogram.
  This can finish sooner and needs no chain. The guards replace
  that stream processing and expose only terminal times to the
  decoder. In particular, no listener reads out a 1,023-bit bitmap.
* When the answer must be public, the serial binary lower bound
  applies already to deciding whether h₁ is zero. Make the first
  BUSY wire visible to everyone, with a common START reference.
  For r=512 and k≥1,328 the aligned four-clock cold
  budget beats 9k+1. With six owners that argument gives no
  such advantage. Hardware parallelism and fanout are real costs.

```sh
python3.12 -B -m unittest test.test_collective_runs test.test_collective_relative
lake --no-cache build Pinwheel.Collective.FilterChain Pinwheel.Collective.RelativeSend Pinwheel.Collective.RelativeChain
```
