# What if a wire were an addressable table?

## The comparison

At `3f6e249a` the [22-chip program](collective-quiet.md)
has one unexplained regularity. A grant late by
one tick behaves exactly like deleting a dependency
in 4,096 tests. Try to give this a meaning at the
source level for **all** inputs, rosters and
questions. Keep the earlier evidence at its
recorded revisions.

On the same connections try addressing any
earlier entry on the inhibition bus. Keep every
guard, opcode, output assignment and START
operand. Move time from the prefix into the
delay after the guard. Can we select a previous
job, choose which of its events to act on,
and still make an offer at our assigned date?
Can a timing fault become an exact edit to the
program, including through feedback?

* Seek a **compositional** guarantee. Independent
  integral lags 0–2 throughout, also allow 3 or
  4 on blocker taps. Test a guard up to eight
  times. It must match immediately or after
  5–7 clocks, with no interference from another
  date. The last condition should be challenged.
  Require the same grant apertures, reader
  deadline and clean completion as before.
* Keep one setting local to each listener.
  Count distinct grant functions separately
  from functions a continuation can observe.
  Check a table of all pairs using packed
  columns, up to 155,925 programs, seven
  rows, one operation per column of 4,096
  assignments. Check packing independently
  with scalar cases. Compare with full mask
  sweeps for chosen programs and with
  independent digital replay for a few.
* Use the [existing limits](collective-language.md#comparison-contract)
  and [short path](collective-showcase.md#short-path-to-test).
  Keep fresh `quiet-*` or `dial-*` attempts.
  For each small digital comparison use up
  to a million chip edges and ten minutes.
  Keep the earlier cases and failing controls,
  and define any larger replay here before
  starting. One proof thread alongside a
  workload. No physical or competition changes.

## A small theorem to start with

This [arithmetic proof](../../Pinwheel/Collective/FlowQuietDial.lean)
needs only Lean Init. Run it separately.

```sh
lean Pinwheel/Collective/FlowQuietDial.lean
```

Put a seven-tick low on a 36-tick calendar.
A missing request starts at −11 relative to its
date. A grant starts at −2. A refused request
starts at +3 through +5. Each path adds 0 to 2.
Listen for the first high on or after time −s.
A useful schedule keeps every other date out of
the first eight samples, gives a first-sample
answer independent of delay, and waits either
zero ticks or 5–7. This preserves the three
events at the next transmitter.

**Exactly** these advances from 0 through 35
meet that contract, for any possible other dates
and valid pulses. `advances` proves both directions.

| Clocks early | When must the listener wait? |
| ---: | --- |
| 0 | The earlier job won |
| 9 | The earlier job was never requested |
| 12 through 22 | Never |

For example 8 fails. A skipped pulse on a
zero-delay tap releases after only four misses.
23 can encounter a late refusal from the
preceding date. This is a local contract with
arbitrary surrounding pulses. An actual
workload may admit more schedules.

Use 0, 9 or 18. Add whole periods to listen to
an earlier date on this same wire. A delay of
3 or 4 on the selected tap makes **any** of
these tests pass on the first sample. The
choice no longer depends on the earlier job.
`Dial.test`, `isolated` and `occupied` prove the
per-pulse facts. One speaker per date matters.
The [overlap](../../Pinwheel/Collective/FlowQuietVote.lean)
example with two would break the waiting rule.
Local `quiet-proof-31..32`. This step alone
does not cover instruction timing or feedback.
