# Lean timing and physical hold repair on the 8×4

## Question and decision rule

Can a local Lean calculation identify small data-path repairs on the actual
Pinwheel chip and predict which ones survive routing? Compare derivatives
of the [December rehearsal](streaming-8x4-submission-20261226.md) on its
fixed 8×4 outline and pins. Keep its RTL, evidence bundle, submission
workflow and selected layout unchanged. No public release, filing, hosted
run or new allocation is part of this experiment.

Use the filled November ODB
`dc654986c54512095c243407ea481ad3675a0269870ee4715dcbd1bd632c6a73`.
Replay the 20 ns clock under both sets of constraints. The original settings
have 200 ps uncertainty and no derate. The stock settings include 250 ps
uncertainty and 5% early and late derates. Each uses three Liberty corners
and three draft extraction models. Count each endpoint once across cases.
A negative slack in **any** case fails the endpoint. No clock, timing
exception or period change is a remedy here.

Measure all 6,039 register inputs and 12 timed outputs, every pulse-width
check, the electrical limits, the two audited shifts and annotation coverage.
Compare RTL and gate next-state and output functions, initialization and the
public trace. A route with shorts, unconnected nets or failed physical checks
cannot support a closure claim. A passing derivative still needs its own
layout, connectivity, power and integration evidence. The
[qualification gates](status.md#fabrication-blockers) stay open.

Use fresh names under `build/lean-timing/`. Run one full-chip CAD job at
a time under the existing heavy-job lease. Use the pinned local images
offline with read-only inputs, one CPU, at most 6 GiB for routing and 3 GiB
for timing. The initial route limit is one hour per run. The six-cell
trial took about 11½ minutes. Expect the full trial to take longer. Retain
incomplete attempts and diagnostics. Stop promoting a result at the first
failed gate. Use subsequent runs to test a specific explanation of the
failure. Time and disk costs accumulate across runs.

## Two uses of Lean

1. [Closure.lean](../../Pinwheel/Timing/Closure.lean) intersects exact
   integer windows across the cases. A cell must give at least the required
   hold gain and cost at most the available setup margin. An empty intersection
   rules out a fixed ideal delay in this model. Exhausting a finite catalogue
   rules out only those entries under their supplied assumptions. The
   self-feedback theorem rules out changing a path by shifting the same
   register's launch and capture phases equally.
2. [Propagation.lean](../../Pinwheel/Timing/Propagation.lean) checks a local
   inequality on every represented arc and proves an interval bound for
   every finite path. [Clock.lean](../../Pinwheel/Timing/Clock.lean) proves
   the common delay cancels for a shared clock segment. The
   [executable](../../test/TimingGraph.lean) follows each launch through
   the rising and falling pin graph and takes separate extrema for setup
   and hold. The parser, graph coverage, shared-segment identity, delay
   tables, slew calculation and physical interpretation remain external
   premises. The native executable applies a proved checker. The kernel
   does not replay the large input files.

The [screen](../../scripts/timing_closure.py) starts with a 5 ps exploratory
reserve. Its conservative-looking cell effect pairs are hypotheses on
**net endpoint changes**. The physical experiment measures the smallest
hold gain and largest setup cost over all 18 cases for each edited endpoint,
and reports collateral changes separately. A 10 fs comparison tolerance
in the graph experiment only locates disagreements. It never converts a
negative timing slack to a pass.

## Baseline and pilot

The normalized 108,918-row measurement hashes to
`de20a2af22ddfdca795b22d5ce61b055e774edbd5351c1d195b3602cdcab891f`.
The native screen selects 4,821 buffers, 128 first-strength delay cells
and one second-strength delay cell at the 5 ps reserve. The six-cell
pilot samples the two shift paths, worst self-feedback path and three
largest deficits. It changes only private data leaves and passive sites.

| Local run | Worst hold (ps) | Worst setup (ps) | Failing hold endpoints |
| --- | ---: | ---: | ---: |
| Original settings, reference | 31.644 | 1,534.390 | 0 |
| Stock settings, reference | −56.632 | 493.092 | 4,293 |
| Original settings, pilot | 35.664 | 1,534.390 | 0 |
| Stock settings, pilot | −48.950 | 493.090 | 4,286 |

All six cleared the requested reserve. The CRC capture changed from
−1.745 to +72.136 ps, request from −33.390 to +63.346 ps and the worst
self-feedback register from −14.009 to +22.138 ps. The router also changed
five other nets, including a clock leaf. A seventh endpoint recovered and
none newly failed. The six observations fit the assumed effect pairs, a
small sample. The router, OpenROAD antenna, electrical, Boolean comparison,
negative controls and public replay passed on the pilot.

## Scaling experiments

Straight replacement of empty sites sends buffers far from their registers
in the dense core. In an alternative placement, a four-site buffer can
replace a private constant-high reset source. Keep the donor's original
register and assign at most six additional reset pins in the first full
run. Independently check the old and new terminal sets, the logic functions,
the reset connections and the extracted loads. Count 6.43 fF per reset
pin, rounded up from the largest upper endpoint of the three pinned Liberty
capacitance ranges, plus wire capacitance. Compare against the 0.3 pF
library default. This is an engineering screen. The library declares the
tie-high output open drain. The permissible shared use and electrical
behavior in silicon need independent confirmation.

If congestion prevents this route, test a placement with the same logic
but shorter wires. Combine gaps smaller than four sites by sliding up to
three neighboring logic gates by at most three sites on their own row.
Exempt registers, clocks, existing ties and diodes. Require the old and new
occupied site sets to agree using the actual LEF widths. Separate this
multi-factor placement search from a causal claim about one timing arc.

## Local receipts

The following paths are relative to `build/lean-timing/` and are ignored
by Git. Retain the input bundle and local PDK as well as the ODB, DEF,
netlist, logs, SPEFs and SDFs used by any promoted measurement.

- `pilot-01/route/edits.json`, `pilot-review-02/report.json`,
  `pilot-review-02/effects.json` and `pilot-logic-01/report.json`
  bind the first physical measurement and equivalence check.
- `reference-01/report.json` binds nine SDFs to the frozen matrix.
  `graph-test-02` retained paths through constant-driven pins. Deriving
  those constants independently from Liberty functions eliminated the
  three large fast/MAX hold discrepancies in `graph-test-03`.
  Omitting all non-unate default arcs in `graph-test-04` loses accuracy.
- `graph-frozen-01/report.json` compares 54,459 endpoint/case pairs.
  The SDF replay chose the same worst hold source in every case. Three
  hold values exceeded the 10 fs comparison tolerance. One fast/MIN
  result at `engine.core._0661_/D` was −0.0766 fs against a displayed
  zero. Preserve this sign difference. Setup has larger discrepancies.
- `bulk-01/route/container.log` records an OpenDB wrapper identity error
  before placement. The retry selects drivers by output direction.
