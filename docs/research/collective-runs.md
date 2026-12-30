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
