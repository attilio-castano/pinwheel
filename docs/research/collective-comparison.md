# Comparing raw words with feedback

Part of the [collective protocol study](collective-protocols.md).
The result is one bit from a reader. Neither sender knows the other's
data. They transmit unexpanded equal-length inputs most significant bit
first. All four chips run the same unchanged Pinwheel design. There are
three different [programs](../../scripts/collective/programs.py) and
three pulled-up wires.

## How a mismatch persists

| Device | Input 0 | Input 1 | Output 0 | Output 1 | Output 2 | Words |
| --- | --- | --- | --- | --- | --- | ---: |
| A | GO | unused | X | X | Y | 5 |
| B | GO | unused | Y | X | Y | 5 |
| C, latch | X | Y | X | unused | unused | 2 |
| D, reader | X | Y | GO | unused | unused | 3 |

All drivers only sink or release. The two senders A and B load identical
words. Their connection of output 0 gives them different roles. Both
hold X and Y low while waiting for GO. Each receives its complete TX
operand before launch. C runs a guarded stream of length one that releases
X while waiting for (X,Y) = (1,0). **On completion C holds X low in
idle**. D pulls GO low as it starts waiting for (0,1). A, B and C are
already armed by then.

If C sees its pair at raw time t, X stays low starting at t + 5.
If D sees its pair at u, it reads X at u + 3. That is the result.
D has a drive-wait followed by a one-clock low receive cell. The raw
sample accepted by the cell arrives three clocks after the sample that
satisfied the wait. The reader halts at u + 7.

A and B finish every frame with two fixed pulses. The first offers (0,1)
to D, then sets the unforced value of X to the answer for equal words.
The second offers (1,0) to C if it has not already latched. Both detectors
can finish even for identical data. The flag clears when C starts the
next transaction and releases its output. Keep X and Y low at that point.

## Choosing the comparison

Each bit pair is visible for three clocks. The fourth clock is the
boundary between cells. For equality both senders hold their data low
at that boundary. For ordering both release. On the first difference
there are two possibilities.

* If A has zero and B has one, D sees its pair immediately. Its sample
  three clocks later falls **on the boundary**. It returns that level.
  C cannot change the answer in time.
* If A has one and B has zero, C sees its pair first. Y stays low for
  at least two clocks, so D cannot read until C has forced X low.
  The answer is zero regardless of later bits.

For equal words the first pulse at the end decides the result. Set its
high-phase output to produce the desired tie value. Thus the boundary
sets the result for A < B, the first pulse sets the result for A = B
and the latch sets the result for A > B.

| Comparison | Boundary | Tie | A > B |
| --- | --- | --- | --- |
| A = B | low | high | low |
| A < B | high | low | low |
| A ≤ B | high | high | low |

A predicate change modifies the sender images. The receivers keep the
same programs. Fresh operands for a fixed predicate need no reload.
The [pin tests](../../scripts/collective/equality.py) also include a
slower equality mode in which both senders actively blank both wires
during low phases. Its control with one low and one high clock fails on
01 versus 11. The reader accepts the following pair's one and incorrectly
reports equality. Every owner still releases.

## Costs and scope

For the four-clock version the first data sample follows GO by five
clocks. The end pulse starts at 5 + 4n for n bits. The reader finishes
by 12 + 4n and the last sender by 19 + 4n. The 15 eight-bit RTL tests
in `eq-02` gave a 44-clock latest reader completion and 51-clock last
sender completion from GO. The full transaction with serialized hosts
took 4,425 clocks after installation. It used four STARTs, two TX
exchanges, eight empty exchanges and four releases. Issuing the last
START overlaps evaluation. These clock counts are specific to the
connected test and transport settings.

The eleven-slot [positive threshold bound](collective-protocols.md#can-positive-agreement-use-fewer-slots)
still applies when the only observation is a threshold of the
intersection. Here C can change the line that D reads. The cost is a
fourth chip, a third wire and tighter synchronization. Under fixed
programs, fixed widths, fixed schedules and private inputs conveyed only
by binary TX payloads, each sender needs at least eight bits for any of
the three byte comparisons. Otherwise two inputs would produce identical
traffic against every fixed opponent. The corresponding two rows (and
likewise two columns) of each comparison table are distinct.

These tests assume aligned digital clocks, an empty receive slot, the
specified arming order and preloaded inputs of 1 to 64 bits. They make
no electrical or skew guarantee. A raw equality answer can itself be
cheaper for a host that already has both words. A protocol here
matters when the input producers are separate and a small fixed engine
is meant to act directly on their interaction.

```sh
python3.12 -B -m unittest test.test_collective
python3.12 -B scripts/check-collective.py --tag compare-example \
    --suite raw_equality --suite ordering --suite equality_control
```

The portable tests compare the mathematical waveform with all ordered
byte pairs for all three predicates. The pin suites use selected
transactions and compare every wire transition and completion time
to the predicted trace.

## Proof boundary

[Comparison.lean](../../Pinwheel/Collective/Comparison.lean) checks the
digital waveform model with one sample per clock, three data samples,
one boundary sample and the two closing pulses. It solves the feedback
condition directly. C sees the actual clamped X, including its own drive.
`latch_time` proves its first detection time equals the one on the
unclamped signal. `live` and `unique` establish existence and uniqueness
of the two response times. `first_difference` proves the local decision
rule. `comparisons` derives the three relations for any equal-length
Boolean lists. `payload_bound` covers any deterministic network with
the fixed-width input restriction above.

```sh
lake --no-cache build Pinwheel.Collective.Comparison
```

This result assumes the two delays and the emitted waveform. The Python
tests check those assumptions at public pins on selected executions.
The [linked-machine proof](collective-protocols.md#what-the-connected-proof-checks)
covers a different pair of instructions.

[Sender.lean](../../Pinwheel/Collective/Sender.lean) derives the waveform
from the Ready transition function. Its starting point is `SourceArmed`.
The program is already running, the operands are fully accepted and the
pending shifter and FIFO contents represent the given nonempty bit list.
The result includes the four leading holds, both closing pulses and the
completed state just after edge 19 + 4n. [ComparePrograms.lean](../../Pinwheel/Collective/ComparePrograms.lean)
checks the encoded words. [Preloaded.lean](../../Pinwheel/Collective/Preloaded.lean)
carries the operand through reservations and the clocks between them.
This leaves the public command sequence that establishes the starting
conditions outside the sender proof.

## Four connected machines

[`Comparison.network`](../../Pinwheel/Collective/Network.lean) derives
that model and the answer from four histories of `StreamingReady.step`.
Time zero is the first raw clock with GO pulled down by the reader.
`Wired` supplies the connections in the table above. `Ready` requires
both payloads accepted, all four waits armed when the first sample
emerges from each synchronizer, an empty reader FIFO and no latch
restart before clock 4n + 8. The host can release a completed latch.

1. [Wires.lean](../../Pinwheel/Collective/Wires.lean) resolves the
   two sender histories before any intervention by C. It also checks
   that the senders drive only zero.
2. Use the first (1,0) in this history to predict C's match. Induction
   shows C is still waiting and has left X alone up to that point.
   [Detectors.lean](../../Pinwheel/Collective/Detectors.lean) gives
   the five-clock delay to idle and proves retention through release.
3. Substitute the resulting history into the actual inputs of D.
   On the first (0,1) at d the reader will use X at d + 3. The output
   event occurs at d + 5. The receive FIFO contains the one-bit answer
   in state d + 6, even if a pop was requested on the capture edge.
   D has completed in state d + 8.

This proves all four completions, including bounds c ≤ 4n + 14 and
d ≤ 4n + 5 on the detection times. The formal result is conditional
on those starting states, the digital connection and runtime rules.
It does not assume the transmitted sequence or either match time.

```sh
lake --no-cache build Pinwheel.Collective.Network
```

## Four simultaneous host ports

[clocked.py](../../scripts/collective/clocked.py) replaces one host
transaction at a time with four independent quad ports sharing a clock.
This requires more host I/O. It holds the two sampled inputs at zero
during separate cold uploads. Connect the three nets after upload.
Both senders and C start together. The reader START overlaps the two
payload EXCHANGEs. Public pins still carry every command and response.

| Common clock from join, zero based | Event for an eight-bit comparison |
| ---: | --- |
| 0 | Begin START frames on A, B and C |
| 245 | Begin the TX frames on A and B, and START on D |
| 337 | First GO sample |
| 342 | First data pair |
| 388 | Both senders halt on this edge |
| 493 | Begin four empty exchanges |
| 741 | All four responses checked, including reader data and CRC |
| 989 | D has acknowledged the export and the other three are free |
| 1,234 | All four released with successful responses |

The `concurrent` suite uses 1-, 8-, 33- and 64-bit inputs on each image
without reinstallation. Waiting an extra 30 clocks before polling the
64-bit case covers its later completion. Per experiment the four cold
uploads use 1,471, 1,471, 736 and 981 pin samples respectively. They
are excluded from these operating costs. The per-chip host work is
still substantial even though some of the clocks overlap.

## From arbitrary power-up registers to a host response

[Board.lean](../../Pinwheel/Collective/Board.lean) steps four frontend
and core sessions on the same edge. It resolves the three nets before
stepping any session. The [script](../../Pinwheel/Collective/Schedule.lean)
uses the timetable above. The [checker](../../Pinwheel/Collective/Check.lean)
checks cold uploads, runtime commands, the actual queue and guard
contents at launch, the received packet and the final host and engine
states. A deselected idle host supplies the continuation for the
infinite histories used in the general theorem.

* `Board.operated` applies the four-machine theorem with those checked
  premises. This connects to the arbitrary-input reasoning at GO.
* [Hardware.lean](../../Pinwheel/Collective/Hardware.lean) separately
  steps four instances of the typed package using the canonical pad
  descriptions. `operating` relates the two models at every cut after
  GO. `delivered` proves the packet on the reader's UO[3:0]. The
  response field at bit 112 holds the comparison result. `parsed`
  checks the header, sequence, tag, count, flags, data and CRC.
* [ComparisonRuns.lean](../../PinwheelWitness/ComparisonRuns.lean)
  supplies three concrete certificates by kernel reduction.
  [`three_results`](../../PinwheelWitness/Comparison.lean) derives
  the complete replies and release from arbitrary initial package
  registers. It covers 128 < 127 (false), 165 = 165 (true) and
  127 ≤ 128 (true). In the first case the second pair would give
  the wrong answer if the latch were removed.

```sh
lake --no-cache build Pinwheel.Collective.Hardware
lake --no-cache build PinwheelWitness.Comparison
```

The first kernel proof for general bit lists begins at an armed cut.
These three witnesses establish that the host assumptions can be met.
They do not quantify over all byte pairs at the package boundary.
The proof uses the typed digital design. RTL and placed-netlist
observations are separate tests.

## Replaying the public edges

```sh
python3.12 -B scripts/check-collective.py --tag cold-example --suite cold
```

Add the [guard-03 input arguments](collective-protocols.md#replay) to
check both simulators. [CollectiveTrace.lean](../../scripts/CollectiveTrace.lean)
emits the sampled source model's public history for the three witnesses.
The [comparison](../../scripts/collective/correspondence.py) requires all
20 bytes of every record, including reset, upload, the raw inputs,
pre-edge MISO, post-edge enables and final release. It reports the first
differing device, edge and field. The extractor runs as a Lean program
independently of the simulator. The kernel proofs cover the typed
package. The byte comparison checks the two executions empirically.
