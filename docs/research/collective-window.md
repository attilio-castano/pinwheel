# Can the cold crossover survive skew?

## Experiment

Take [the four-program veto](collective-compatibility.md#a-veto-after-the-last-bit)
from `a82884af`. Relax the common launch assumption and allow
different delays on different input paths. Preserve the same
four devices per party, host transaction count, program length,
one shared D wire and the three private lines. Count added output
taps on the private need line Y and any extra elapsed clocks.

For c = 1, 2, 3 try a period p = 2c + 2. Release D at a TX
boundary, and use the first p−1 clocks for a supply. Attach one
spare output on each transmitter to the need line. The extra
outputs sink Y in the c clocks before and the c clocks after
the center, respectively. Test needs only at the center of the
supply body. A centered sample has to stay within the body even
under a displacement of c clocks in either direction.

Write E = 338 + pk in the local coordinates of each party. Keep
Y low through E+3, then release it. Remove the last-low detector
marker. The first local match should report at t+5, either by
E+2 on a missing item or at E+9 on clean termination. The need
sender polls from E+2. Try a pulse of length 2c+1 beginning at
E+8 or E+15. Strobe at E+8+c. Check that every receiver sees
every early veto and no late veto. An unconditional low covers
the late pulses. Unlike the aligned version, the edges of a vote
can reveal the offset of its sender. The claim concerns only
the common decision.

Use the [original allocation](collective-protocols.md#initial-allocation)
and [same replay procedure](collective-protocols.md#replay). First
try all short ternary pairs and controls one tick outside. Then
check a short sequence and one 31 × 4096 transfer under simultaneous
source execution. Budget an additional 2.9 million RTL chip edges
and a shorter gate check if the measurements agree. Stop at
unexplained divergence or resource pressure. Prove the timing
inequalities for variable offsets at the decision samples. Keep the
logical delay model distinct from any electrical or clock-domain
claim. The programs, simulations and generated receipts stay local.
