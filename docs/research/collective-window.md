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

## One tick on either side costs eight clocks in all

For a supply sample with radius c the entire interval of 2c+1
ticks about the center must be inside its body. There must also
be at least one released boundary tick. Thus p ≥ 2c+2, with the
center forced at equality. A single positive vote pulse similarly
needs 2c+1 ticks. [VetoWindow](../../Pinwheel/Collective/VetoWindow.lean)
proves these local limits. They apply to centered sampling and
single pulses. Multiple samples or a different encoding could change
them.

The proposed schedule works at c=1,2,3. The private need Y is
released only at a needed center and from E+4. A missing offer can
first trigger as late as E−c−2. Its report reaches the poll by
E+2. A safe party cannot trigger until E+4 and then reports at
E+9. Thus the two possible pulse starts are E+8 and E+15 and
each lasts 2c+1 ticks. Even at c=3 all possible read instants are
in the first interval and none in the second. An unconditional
mask covers the latter. Adding the two private sinks on Y costs
no additional wire.

The proof uses [strict causality](../../Pinwheel/Collective/Causal.lean)
to give a unique feedback trace. `decision` proves the verdict
for every participant. `fires` identifies each first match for
the delayed version, and `completes` gives a finite bound. Each
sampled relative offset, including the reader's, may vary within
[−c,c]. This is an event proof. The exact raw waveforms and
installed words are checked separately.

The [pin trials](../../scripts/collective/window_pins.py)
cover 21 small cases, and two controls just outside each radius.
At delay c+1 a supplied item can be mistaken for an omission.
A real veto can also reach one reader only, giving opposite
answers. These are successful transfers with bad decisions.

At c=1 the 31-party 4,096-item test in `skew-source-02`
has 545 relative offsets of −1, 336 of zero and 80 of +1
in the 961 directed paths. All readers reject. The job used
5,022 commands on 124 ports in 18,954 clocks, eight beyond the
[aligned version](collective-compatibility.md#a-veto-after-the-last-bit).
The extension is seven clocks of local schedule and one clock
of launch spread. The 20,481-bit serial lower bound still applies.
At p=6 or 8 that comparison cannot give a win at this party
count. The [duplex version](collective-vote.md) keeps radius one
and eliminates the extra reader.

```sh
lake --no-cache build Pinwheel.Collective.VetoWindow
python3.12 -B -m unittest test.test_collective_window
```
