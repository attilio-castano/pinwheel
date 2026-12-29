# Computing together on the Pinwheel pins

Investigation opened 2026-12-29 on `codex/collective-protocols` from
`37b4ef8f`. The [competition candidate](status.md#jane-street-entry)
stays fixed. These experiments use the
[public interface](../jane-street-8x4-entry.md#the-architecture) and
[sampled-ready instruction set](../protocols/streaming-ready.md#mechanism).

## Question

Can several chips learn something about their *joint* inputs just by
driving, waiting and sampling? A good first test is to change both inputs
without reloading the programs and get a single answer back from a chip.
Count the cost of choosing the code, pin connections, time reference, host
commands and decoding. A short time on the bus might hide a long upload.
One extra tick can change a decision even when both parties report success.

## Initial allocation

1. Recover the earlier in-memory trials as replayable public-pin tests.
   Keep the incorrect results too. Require independent expectations and
   compare RTL with selected zero-delay guard-03 gate cases.
2. Derive a prediction for synchronized delays. Test equality, disagreement
   and arbitrary finite relations. Look for an optimality theorem with
   explicit hypotheses and a counterexample outside them.
3. Try to displace the best design with a resident program. Compare with
   exchanging the data and with computing on the host. Count the inputs
   to every participant, including helpers.
4. Challenge successes with skew, stalled inputs, unequal clocks, and
   missing or late replies. Separate digital timing from electrical claims.
5. Explore composition and synthesize programs. Prioritize an unexpected
   result or a sharp limitation over adding another protocol name.
   Check useful invariants in Lean and test the emitted words separately.

The approved first investigation is local, with incremental commits. Budget
the initial decision at 12 hours (2026-12-30 07:11 UTC). Prefer one experiment
at a time, up to four simultaneous simulator processes on this 24 GiB host,
and bounded proof builds. Keep new generated results in fresh directories
under `build/collective/` and routine Lean objects under `.lake/`. Stop a
run on invalid comparisons or resource pressure, retain the failure, then
revise the test. No new layout runs, publication or changes to the entry.
Source, evidence and remaining questions belong here under the
[project workflow](README.md#artifacts-and-closeout).
