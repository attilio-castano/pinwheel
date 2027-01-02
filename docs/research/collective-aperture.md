# How late can you hear your own vote?

Keep the [challenge](collective-showcase.md#the-demonstration-to-build)
and the two original voting wires. Use one resident
program and START count 1 for yes, 0 for no.
Test a stream with only output 0 driven low during
its single HIGH tick, followed by a standalone
wait for both low with released pins, then HALT.
A no skips the stream. Could the sampler pipeline
give a late listener the same observation as one
that began polling three clocks earlier?

Test these costs against the [resident echo](collective-echo.md)
and the [normal-return obstruction](collective-record.md).
Count clocks from acceptance, including the exact
raw pair each wait can see. Try one-clock changes
to the guard budget, HIGH duration and path delay.
Keep failure histories for both the bounded and
unbounded versions. Check whether avoiding FAULT
requires a participant that cannot return to service.
For comparison, take the pulse off the end of the
resident echo and try holding the wire low in idle.
Charge the use of the wiring after termination.

Use previous [comparison limits](collective-language.md#comparison-contract)
with fresh `record-proof-*` or `aperture-*`
attempts, one Lean thread, up to 10,000
mathematical histories with at most 256 clocks
each per short comparison, up to 1 million
chip edges per short replay on the original
public pins. Use the existing parallel runner
and verified model inputs from the [prior replay](collective-showcase.md).
Treat models, RTL, zero-delay gates and
physical timing separately. Keep the entry fixed.

## When a delay helps

The first trial `aperture-rtl-01` checks
139,517 chip edges in 13 votes including
a five-vote series on one upload. With the
shortest pulse, 4 polls work. Losing one
poll, gaining one HIGH clock, or delaying
the good sources by one tick can split
honest decisions. Even waiting forever
does not cure the extra HIGH tick.

Try a more precise contract. Let each honest
**sender** have a fixed transport lag in
[D,E], the same for every receiver. Allow
different senders to have different lags.
Keep the fault's delivered waveform common
and otherwise arbitrary. Try pulse width H
and start s. The no voters listen starting
at raw 1, the yes voters at s+H−1. Test the
following proposed necessary and sufficient
conditions with finite budgets B.

* D ≥ H−1. The earliest pulse starts no
  earlier than the late listeners.
* E−D < H. The pulses cannot miss one
  another when all honest voters say yes.
* B ≥ s+H−1+E. The early listeners stay
  long enough for the latest pulse.

At H = 2 and s = 4 this predicts [1,2] and
B = 7 can work where [0,1] fails. Compare
an extra tick at just one receiver. Separate
a theorem about observation intervals from
a proof about `Ready.step`. For the finite
sweep use at most 50,000 input combinations
with at most 32 raw times each, including
trials built deliberately to fail.

The [finite comparison](../../test/test_collective_aperture.py)
covered 11550 histories. Use one clean yes
source and a fault in the opposite bank, then
all yes with opposite extreme delays. The
initial name `aperture-source-01` was already
taken by an older study. Creation stopped
before the test. `aperture-vote-test-01`
mistook a packed request for a record of
source fields. `02` rebuilt the START requests
and passed. In `aperture-rtl-02` all 22 votes
matched the predictions, including the splits
and unanimous failure outside the contract.
235,970 RTL chip edges. Replay with

```sh
python3.12 -B scripts/check-seven.py --aperture --tag fresh-pulse
```

Compare the common topology with guard-03 using
the same optional arguments as the [echo](collective-echo.md).
Keep the six other tap configurations in RTL.

[The interval theorem](../../Pinwheel/Collective/SevenExtremes.lean)
confirms all three inequalities exactly. Encode
H−1 as `extra` and use 0 for an unbounded
budget, dropping just the last inequality.
In the abstract model s can be any integer
starting at 2. On the program below s is at
least 4. Two tests suffice to reconstruct
this entire timing rule.

* Let device 1 be the only honest yes. Let
  device 4 help for just one raw clock during
  its pulse. Agreement requires both kinds of
  listener to include that tick or both to miss
  it. This holds in the whole range of possible
  pulses.
* With all honest votes yes, put A at the
  earliest delay and B at the latest, with a
  silent fault. There must be an overlap seen
  by the late listener, hence by both. Walking
  back to the earliest pulse start, the early
  listener is already listening. Walking past
  its final poll, the late listener would still
  be listening. Therefore the entire pulse
  range must fit inside both windows.

Conversely, any low on both banks needs an
honest pulse. Inside the limits, everyone
will see that pair. Unanimous yes has a
common tick at s+E. This covers **all**
clock-by-clock adversarial actions in this
[interval model](../../Pinwheel/Collective/SevenAperture.lean).
A width exists for an ample budget exactly
when **E ≤ 2D**. The shortest width is E−D+1
and its minimum finite budget is s+2E−D.
That is a direct synthesis rule, with the
chip's field bounds still to check.
Local `record-proof-26..27`, `27/joint.log`.
This is a different assumption from the
per-tap delay bound of the held ballot.
