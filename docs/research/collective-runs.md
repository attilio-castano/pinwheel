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
