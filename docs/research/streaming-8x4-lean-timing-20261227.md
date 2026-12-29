# Lean timing and physical hold repair on the 8×4

## Decision on December 28

Use **`guard-03` for the local Jane Street rehearsal**. The
[guard-03 release study](streaming-8x4-guard-release-20261228.md) binds
this route to the ZIP, selector, reset and electrical checks. The
[November fallback](streaming-8x4-submission-20261226.md) stays frozen. At 20 ns, buffers near the receiving registers
and targeted changes to the input and return paths removed all
4,293 stock hold failures on the routed chip. No exception or
clock change was needed. The cost was about 283 ps of stock setup
and 9,332 of 240,957 decap sites. All 13 local checks passed
on [this GDS](#full-replay-of-guard-03). Fabrication remains open.

| Minimum slack (ps) | Hold | Setup |
| --- | ---: | ---: |
| Frozen, stock | −56.632 | +493.092 |
| Guarded, stock | +27.178 | +209.649 |
| Guarded, 198 measured 5% cases | +27.166 | +209.550 |
| Guarded, 72 loaded 6% cases | +22.615 | +7.541 |
| Guarded, independent wire choices from both extractions at 5% | +3.723832 | +87.717703 |
| Same independent choices at 6%, stress control | −11.692306 | −101.551292 |

The [joint check](#one-host-decision-across-the-measured-and-mixed-cases)
asks for 25 ps on the 198 cases, zero at loaded 6%, and 1 ps
under independent wire choices at 5%. With ±100 ps launch error
and the projected row, **2.166 ps of hold and 7.541 ps of setup**
remain beyond those requests. The 6% independent-wire stress
lies outside that set. Its internal failures survive later inputs.
The [crossing analysis](#where-does-the-remaining-margin-run-out)
shows where that model loses margin.

First obtain the actual location, extracted host delays and an
arrival guarantee for the raw data and reset relative to the
clock. At zero nominal offset all 12 samples on the row fit but
only 18 of 52 fit across locations. A common +250 ps offset
clears all 52 in the model. The [individual tests](#which-input-launches-need-to-move)
show why delaying reset alone is insufficient. With equivalent SDC input bounds, use
the [absolute check](#test-a-host-timing-delivery-directly).
The [ideal clock shifts](#how-much-could-clock-changes-buy) would
need sub-ps error control even on the finer grid. The host also has
[return timing obligations](#what-changes-for-a-returning-bit).
The parent data are from a control, with no placed Pinwheel
load at the selected site. Recheck timing, shared reset drivers,
power and reliability on the accepted extraction of the actual
integrated chip before considering promotion.

For a short route through this record, start with the
[fast local commands](../validation.md), the
[site bound](#the-failed-3-ps-placement-gives-a-tighter-bound),
the [routed result](#route-at-the-site-limited-guard), and
the [evidence replay](#local-receipts). The earlier failed
experiments explain the choices and their limits.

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

## Timing calculations in Lean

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
   [executable](../../test/TimingGraph.lean) checks the rising and falling
   pin graph, taking separate extrema for setup and hold. The parser,
   coverage of the physical design by this graph, delay tables, slew
   calculation and physical interpretation remain external premises.
   Lean's kernel checks the general theorems. The native executable runs
   their checks on the large input files.
3. [UsefulSkew.lean](../../Pinwheel/Timing/UsefulSkew.lean)
   computes the least added clock delays for supplied path
   constraints. [ClockError.lean](../../Pinwheel/Timing/ClockError.lean)
   gives the exact additional reserve needed for independent
   errors at the clock leaves. The [cycle on the chip](#why-the-clock-margin-is-so-small)
   makes a physical clock repair unattractive.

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

### What failed at chip scale

The first complete route, `bulk-02`, displaced 3,999 private tie-high
sources. The 936 donors drove at most seven loads each and the largest
estimated load including extracted wire was 0.143133 pF. The router
also changed 2,722 other signal routes, including 146 clock routes.
The `wire-01` retry selected 132 problem nets from wire capacitance,
electrical and antenna reports. It preserved the placed cells and exact
netlist. Both passed the complete-state comparisons, reset and next-state
negative controls and the same public replay. Both failed physical gates.

| Stock cases | Hold (ps) | Setup (ps) | Negative hold / setup endpoints | Worst slew / capacitance counts | OpenROAD antenna nets |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reference | −56.632 | 493.092 | 4,293 / 0 | 0 / 0 | 0 |
| First route | 2.925 | −3,719.437 | 0 / 15 | 48 / 29 | 11 |
| Wire retry | 2.833 | −1,534.048 | 0 / 7 | 28 / 16 | 1 |

The 4,293 count is the union over all nine stock cases. One case alone
has 4,290 negative endpoints. Four thousand distinct negative launch
and endpoint pairs feed back to the launching register. Changing the
clock period alone leaves the same-edge hold calculation unchanged.

**The six-cell estimates failed to scale.** The minimum buffer hold
gain over the first route was 30.669 ps. The largest setup cost was
7.550284 ns. Of the 4,950 edits, 3,286 exceeded the estimated upper cost.
All 15 negative setup endpoints had a long detour on at least one side
of the new cell. The worst slow/MAX path started at `rst_n` and ended
at `engine.core._3210_/D`. The last original gate and the buffer alone
accounted for 3.485 ns and 2.455 ns of delay. The wire retry reduced the
number of edited branches at or above 80 fF of wire capacitance from 121
to 53. These results require another extraction after each route.

### A shorter placement

The next experiment used a 15 ps target and a revised buffer hypothesis
of 27 ps minimum gain and 1.3 ns maximum cost. The two endpoints with
only a 500 ps cost option available got first priority for nearby sites.
The stronger delay cell assumptions were 80 ps and 1.5 ns. These choices
use the first route as training data. A passing result must come from
independent measurement of the new implementation.

For `compact-01`, combine gaps smaller than four sites by sliding up to
three neighboring logic gates by at most three sites on their own row.
Exclude registers, clocks, existing ties and diodes. Require the old
and new occupied site sets to agree using the actual LEF widths.
The initial placement moved 1,410 gates and displaced 3,613 reset
sources. Lean selected 4,988 buffers and 172 delay cells. Median distance
from buffer center to D fell from 30.363 to 18.550 µm. The global router
used the full signal track capacity. The driver replaced 60 long two-pin
detours with local Metal2 to Metal4 guides and preserved their Metal1
pin access boxes. Several variables changed together, so the result
cannot isolate the contribution of any one change.

The 34 min 3 s detailed route finished without markers. Original
settings gave +25.046 ps hold and +698.114 ps setup. Stock gave
**+13.093 ps hold and +24.995 ps setup**, with no negative timing
endpoints. Every selected endpoint met 15 ps. Two unedited captures
fell below 15 ps, `engine.frontend._1274_/D` and
`engine.frontend._1309_/D`. The smallest gain through an edit was
28.533 ps. Of 5,160 edits, 271 exceeded the setup cost hypothesis,
including 263 buffers and eight delay cells. The largest cost was
2.542471 ns. The Boolean, initialization and public checks passed.
The 914 shared reset drivers had a worst estimated load of 0.0898005 pF.

This trial still fails 31 slew checks, 16 capacitance checks and 12
OpenROAD antenna nets. All 16 overloaded nets had a moved logic gate.
For instance, on the critical path from `rst_n` to `engine.core._4204_/D`,
the MAX wire load on `engine.core._0192_.Y` grew from about 143 fF to
409 fF. The preceding cell accounts for 1.893 ns of the setup path.
The largest MAX wire load on either side of a **new** cell was only
55 fF. Try a second route for the union of 27 affected nets. Keep
all 5,160 placements, use the new screen for the two remaining guard
misses and measure input repair at the same time. This comparison
tests the whole candidate. Isolating individual causes would take
separate reroutes.

## Earlier external data

Stock LibreLane uses a 4 ns input delay for **both** min and max. The
original 200 ps minimum applies under different clock assumptions. A
route could pass both sets of cases while failing the combination of
early external data and stock clock pessimism.

The archived stock per-input queries give the following minimum
arrival requirements by subtracting the measured hold slack from 4 ns
with delays and slews fixed. The endpoints controlling all eight
entries are registers. The worst case for bit 5 is slow/MAX, even
though fast paths often set the minimum delay internally.

| `ui_in` bit | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Minimum at the clock boundary (ps) | 251.800 | 393.188 | 258.563 | 384.357 | 268.940 | 401.222 | 233.716 | 210.104 |

The smallest setup room from any of these inputs is 9.846771 ns. Test
the prediction on the reference and on a routed derivative. Keep
the stock 5% derate, 250 ps uncertainty, `buf_4` driver, output load and
max delays. The [interface experiment](../../scripts/timing_interface.py)
sets the output min delay to 0.2 ns and tests 0.2 ns and 0 ns input min
delays separately. No exception is added. Both are engineering stresses.
The actual parent launch times, slew and capture requirements remain open.

Use all 18 new cases to screen from zero through three additional
`dlygate4sd3_1` stages just ahead of the original input buffers.
Try a 50 ps reserve on each of the eight data channels. Assume 190 ps
minimum gain and 1.2 ns maximum cost per stage, guided by existing
input cell arcs. Check actual endpoint changes after routing, including
untouched `ena`, `rst_n`, clock and output paths. Reject any implementation
with negative slack, missing endpoints, new electrical failures, a
different response or a physical failure. Expect a few minutes per
18-case timing run and one additional detailed route in the same offline
budget. Recheck the original constraints as well.

| Design | Earliest input (ps) | Negative hold endpoints | Worst hold (ps) | Worst setup (ps) |
| --- | ---: | ---: | ---: | ---: |
| Reference | 200 | 4,303 | −201.223 | 493.092 |
| Reference | 0 | 4,317 | −401.223 | 493.092 |
| Shorter placement | 200 | 9 | −239.724 | 24.995 |
| Shorter placement | 0 | 24 | −439.724 | 24.995 |

The worst early launch for both layouts is bit 5. The 200 ps reference
measurement agrees to 1 fs with the prediction from the stock input
report. The internal repair made this particular miss larger. For
`channel-01`, Lean selected three stages each on bits 1, 3 and 5,
two on each remaining bit and two new private D buffers from the
earlier 15 ps screen. The 19 stages sit within 16.762 µm of the existing
input buffers. The two new internal buffers are about 76 µm from D.

This route cleared all 4,293 failing internal hold endpoints. The
worst stock hold is +15.150 ps at `engine.frontend._1310_/D` and
setup is +434.531 ps at `engine.frontend._1102_/D`. All 16 overloaded
nets and all slew violations cleared. No new fanout violation appeared.
The clock routes on 261 nets differ from the reference. Three Metal3
cumulative antenna ratios still exceed 200. The ratios are 236.92,
264.19 and 215.07. They all concern private branches at repaired
captures. The [protection pass](../../scripts/timing_antenna.py) reads
the failing gate pin, places a single `sg13cmos5l_antennanp` nearby and
verifies the previous and new terminal sets. A diode adds capacitance.
Repeat the timing and electrical checks, including the input stresses.

Both 200 ps and 0 ps stresses gave the same worst setup and hold as
stock before diode insertion. At 0 ps, `ena` had the least hold margin
of any external input at +119.981 ps. Of the data pins, bit 4 was
tightest at +199.390 ps. Bit 5 reached +374.774 ps. The margin now
depends on the internal path at the 15.150 ps register.

## Protected route

`protect-01` derives from `compact-01` through `channel-01`. It has
100,026 instances and 46,178 signal nets. The last two detailed
routes took 789 s and 736 s. The final three diodes are 1.942, 9.362
and 8.277 µm from their target pin by the placement cost. Readback
confirmed zero router markers and zero OpenROAD antenna findings.

Comparing `channel-01` with `protect-01`, the only changed DEF nets
are `engine.frontend._2012_.Y[169]`, `pw_delayed_131` and
`pw_delayed_171`. Comparing total capacitances on matching MAX SPEF
nets shows 142 changes, including 139 without a DEF route change.
Six endpoints changed hold slack by more than 1 ps in at least one
of the 18 original and stock cases. Setup moved by more than 1 ps
at 226 endpoints. The largest setup loss was 46.242 ps. Local edits
need a fresh full-chip comparison.

| Timing cases | Worst hold (ps) | Worst setup (ps) | Negative endpoints |
| --- | ---: | ---: | ---: |
| Original constraints | 77.989 | 1,483.111 | 0 |
| Stock constraints | 15.150 | 434.360 | 0 |
| Stock clock, 200 ps minimum input, 200 ps minimum output | 15.150 | 434.360 | 0 |
| Stock clock, 0 ps minimum input, 200 ps minimum output | 15.150 | 434.360 | 0 |

All four rows cover nine cases. Holding the 4 ns maximum delays and
stock driver and loads fixed, bit 5 at the clock edge now has +375.078 ps
hold. The tightest data pin is bit 4 at +199.390 ps. The tightest
external launch is `ena` at +119.981 ps. This improved input aperture
does not establish the asynchronous sampling or board-level protocol
limits.

The minimum pulse width slack over both sets is 9.686058 ns. The
CRC and request hold slacks are +30.098 and +64.606 ps. There were
no electrical violations. The 914 shared reset sources have an upper
load estimate of 0.0902921 pF under the assumptions above. The exposed
gate interface, all 6,039 next-state bits, output and reset logic,
initialization checks and monitored public replay passed again.

Eight of the 172 internal delay cells exceeded the **hypothesized**
1.5 ns ceiling on setup cost. The largest consumed 1.821767 ns on
`engine.frontend._0614_/D`. Each had enough measured slack. These
observations reject the cost bound as a universal physical guarantee
even though the measured implementation met the 15 ps reserve.

### The two limiting paths

In the stock fast/MIN case, the least hold slack is a **self-loop**
through two gates from `engine.frontend._1310_/Q` to the falling
transition at `engine.frontend._1310_/D`. No delay was inserted at
this leaf. The native sum is 15.150466 ps, including 67.845341 ps of
common-clock credit. Moving the same clock pin at launch and capture
cannot add slack in this model. A further reserve needs a data change.
The least setup slack in slow/MAX is on an entirely different path
from `engine.core._2199_/Q` to `engine.frontend._1102_/D`. Its final
buffer `pw_delay_4991` costs 126.088 ps of cell delay. Keeping the two
short wires on either side was important to that budget.

Native pruning and the exhaustive algorithm agreed on the minima,
launches and shared-clock credits in all 108,918 endpoint transitions.
The two algorithms took 14.348 s and 82.512 s, with 16.613 s of graph
compilation. Relative to the timer, all hold launches and signs
agreed. The largest hold discrepancy was 1.0501 fs. Setup signs
agreed, with one difference above 10 fs and a maximum of 11.2089 fs.

| Protected route input or output | SHA-256 |
| --- | --- |
| Routed ODB | `8f6b7eafbf6ae971fce69dc879fcdcf4c51abf2467b3a820eb32c72718ea7fe4` |
| DEF | `97655a4e41f07c9b958c0aca36ccf83268c7f3b9f4d7e96bd8150c673f960e98` |
| Gate Verilog | `a65e74eef998e422a21baad19ffde25011326de3cd04b19262fec17f72f8a555` |
| Original and stock matrix | `24f56214b41c3262e8d50e5c720ed757d652b3a1413216564610402533f10297` |
| Exported GDS | `fe06bf15926362c1f2999786b1e686dd87646a31fee7ad15670af6a41a073563` |
| GDS normalized for timestamps | `257f50fae99c226a44c3a6429a15b4444e433ad40b744c627986b1c1b0a2d127` |
| Abstract LEF | `b7ecf753ee5c73dc94517dd09ff683e3af05a71e5b13ceb5e6a05c9fad93d81e` |
| Complete reference CDL | `edbe7bab881bb6426ce9ce0f815531e6edca4f837cf03baa89896363a2824f24` |

## What the graph check establishes

[Frontier.lean](../../Pinwheel/Timing/Frontier.lean) keeps a launch
whenever common-clock correction could make it critical. The coverage
check must dominate every predecessor label across every arc.
[Ancestry.lean](../../Pinwheel/Timing/Ancestry.lean) proves the two
clock paths meet at their deepest common ancestor and checks that
clock spread bounds every correction, including discarded launches.
[Attainment.lean](../../Pinwheel/Timing/Attainment.lean) also checks
that each surviving label has a predecessor on a real graph path.
The `closes_iff` theorem makes a reported slack meeting a threshold
equivalent to every represented path meeting it, per capture, transition,
mode and corner. An earlier, fabricated arrival can pass a one-sided
coverage check. A negative control verifies that the witness check
rejects it.

The [adapter](../../scripts/timing_graph.py) reads routed arcs and
apertures independently of the held-out endpoint slack values. It uses
the fixed endpoint inventory and derives constant-driven pins from the
cell functions. The [transition export](../../scripts/timing_transitions.py)
retains the separate input and output polarities of mux select and
XOR/XNOR arcs. It checks all eight records for each such pin pair,
including disabled arcs, and requires unchanged timing results. This
recovers information lost in the SDF representation. Delay calculation
still depends on the pinned timer.

For the reference, the pruned and exhaustive traversals agreed on both
extrema, launches and clock corrections for all 108,918 endpoint
transitions over the nine stock cases. Native execution took 14.207 s
versus 73.203 s with a separate 15.134 s to compile the nine graphs on
this host. The original 18-case window screen took 0.352 s after build.
These times exclude extraction and native delay export.

| Comparison to OpenSTA | Hold | Setup |
| --- | ---: | ---: |
| Endpoint cases farther than 10 fs, SDF alone | 3 | 1,054 |
| Endpoint cases farther than 10 fs, separate transitions | 0 | 13 |
| Largest absolute difference, separate transitions | 1.5382 fs | 11.97085 fs |
| Sign disagreements, separate transitions | 1 | 0 |

The remaining hold sign disagreement is the displayed zero identified
below. All 54,459 worst hold launches agree. Setup launch names are
checked against exhaustive Lean replay. Only hold launch names are
independently compared with the measured matrix. A timing witness
identifies a path through the interval model. Logic sensitization,
correlation between delays and physical confidence in the model require
separate evidence.

## Reusing a measured graph

[Boundary.lean](../../Pinwheel/Timing/Boundary.lean) proves that all
paths with the same change in external delay, uncertainty and period
admit an exact summary by two minima. Capture their witnesses separately.
The hold winner can differ from the setup winner. A later query can
change the critical input or move the minimum to an internal path.
Partition by launch port or internal launch and by register or output
capture. The 11 sources yield 14 nonempty classes per corner. Retain
all 126 rows. The native executable checks that reducing the partition
gives the original minima. The independent reader checks the coverage,
witness and arithmetic, then compares every endpoint with OpenSTA in
each of the three profiles.

Stress testing exposed a distinction hidden by the original stock
minima. With a zero input delay four hold differences exceeded 10 fs
at `engine.frontend._0406_/D`. The largest was 30.365146 ps. Both
data inputs to the mux `engine.frontend._1959_._49_` are constant.
The original export kept a faster default select arc because the
individual transition was enabled. The pinned timer marked its **edge**
disabled. The new export records both levels and rejects the old
seven-column format.

Blindly removing every flagged edge produced a new error as large as
51.677 ps. `engine.frontend._1990_._12_` has only one fixed data input.
The timer's [constant flag](https://github.com/The-OpenROAD-Project/OpenSTA/blob/master/search/Sta.cc#L1860-L1886)
also covers an edge with just one blocked polarity. A
[default arc](https://github.com/The-OpenROAD-Project/OpenSTA/blob/master/search/Sim.cc#L843-L880)
can remain live until a specific condition is known true. The reader
now uses the separately propagated constants to distinguish these two
cases for the exact three CMOS5L families in the graph. It rejects an
unexpected family and retains per-transition checks.

In `cert-frozen-04` and `budget-ref-03` this change brought the
absolute hold residual to at most 1.539 fs on stock and 1.171 fs
on both earlier launches. Each comparison covers 54,459 endpoint
cases, including the same sub-femtosecond sign disagreement at the
displayed zero. Setup retained the same 13 differences above 10 fs.
The extra grouping step took 35.635 s for the whole chip. Fifteen
native queries, including process startup, measured 4.055 to 5.717 ms
with median 4.356 ms. This excludes loading the physical design or
rerunning delay calculation. The default-edge error left the class
minima unchanged in the second trial. Comparing the whole table of
endpoints is how the regression was found.

The resulting bounds assume the very same delays, input driver, load,
slews, clock tree, exceptions and derates. A changed net or electrical
model requires a new extraction and timing run. Changing frequency can
also affect checks outside these single-cycle setup and hold equations.

### A clock feasibility theorem for this chip

[Envelope.lean](../../Pinwheel/Timing/Envelope.lean) proves that a
nonempty family of path groups meets both setup and hold for a uniform
guard `g` exactly when two inequalities hold. For period `P` and
uncertainty `U`, require `U + g ≤ ceiling` and
`P − U − g ≥ floor`. This works for every integer choice in the
graph's units, with a nonnegative guard. The theorem `no_period`
characterizes when even an arbitrarily long cycle cannot help.

The [kernel replay](../../scripts/timing_proof.py) specializes this
result to all 14 class minima in all nine corners. It generates a short
Lean theorem over the 126 pairs of unrounded integers. The kernel reduces
the bounds using `decide +kernel` and rejects a second claim with the
hold ceiling overstated by one unit (10⁻⁸ ps). The native traversal and
physical input correspondence remain separate evidence. The following
decimals are exact in the graph model. Their digits do not imply physical
accuracy.

| Graph and I/O profile | Ceiling (ps) | Floor (ps) |
| --- | ---: | ---: |
| Reference, stock | 193.36801940 | 19,256.91499785 |
| Reference, 0 ps input and 200 ps output minimum | −151.22269365 | 19,256.91499785 |
| Protected, 0 ps input and 200 ps output minimum | 265.15046595 | 19,315.63559915 |

With this earlier interface the reference cannot pass for any positive
period and nonnegative uncertainty in the model. The protected route at
20 ns and 250 ps has 15.15046595 ps of hold headroom. Varying only
uncertainty, the [direct test](../../scripts/timing_limit.py) across nine
corners at 265 ps measured +0.150 ps. At 266 ps it measured −0.850 ps.
Five endpoints failed, four on self-feedback, and setup remained
positive. The protected graph took 36.399 s to partition. Fifteen
subsequent queries took 4.026–5.218 ms, with a 4.104 ms median.

## Alternative wire resistance

The [sensitivity run](../../scripts/timing_resistance.py) repeats the
[November experiment](streaming-8x4-hold-cap-timing-intake-20261114.md#frozen-layout-resistance-comparison)
on the new DEF. Only the nine resistance entries in the MIN and TYP
technology LEFs change. The rule tables, named via coefficients and
extraction options stay fixed. The first attempt, `itf-protect-01`,
stopped when total net capacitances differed. OpenRCX reported a 50 Ω
segment merge threshold. The MIN extraction had 135,393 segments after
the change, down from 138,983. Capacitance can move between nodes even
on the same net.

Require the identical SPEF name map and external terminal lists for
each net. Count all differences in total capacitance and bound them by
one unit in the last of six significant digits. Use the actual new
networks for timing. Of 43,355 nets in each protected extraction,
21 MIN and 25 TYP totals changed by at most 0.0000001 pF. MAX must
match exactly after excluding the SPEF date and tool version. Compare
the whole MAX endpoint matrix including early arrivals. This is a
sensitivity to the extraction inputs. The comparison cannot isolate
the effect of resistance alone or qualify a process model.

The fresh `itf-protect-02` replay passed all 36 cases. Worst hold
and setup in ps were +77.987 and +1,483.111 on the original settings
and +15.149 and +434.360 on stock and both early-input profiles.
There were no electrical violations. The global hold minimum moved
by just 1 fs. In the original and stock runs the changes for individual
endpoint cases ranged from −16.027 to +19.713 ps in hold, and −41.507
to +8.802 ps in setup. Compare the whole matrix when budgeting reserve.

## Seeking 25 ps of reserve

Run [a second screen](../../scripts/timing_reserve.py) with the
36 direct cases and the 36 resistance cases. A repeated MAX control
does not add independent evidence. Allow only keeping the endpoint
or adding one private buffer with the existing 27 ps minimum gain,
1.3 ns maximum cost hypothesis. Preserve the input stages, diode
connections, reset sharing, clock pins and earlier placements.

- `reserve-25-itf` took 0.236 s in native Lean. It selected 42
  buffers, six after a previous repair. This was the same set as
  `reserve-25-first`, which had only the first 36 cases.
- `reserve-30-itf` took 0.242 s. It selected 310 buffers but could
  not cover `engine.core` registers `_1787_`, `_1862_`, `_2914_`
  and `engine.frontend._1105_`. All four also blocked `reserve-30-first`.
  The runner refuses to route the incomplete plan. The 1.3 ns cost
  assumption excludes some options a specific near-site placement
  might enable.

The 42-buffer experiment, `margin-01`, cleared antenna checks and
routing with 100,094 instances. Its logic check matched all 6,039
state bits and the public trace. Relative to the protected route,
42 existing signal nets changed terminals and 53 more were rerouted
with the same connections. No clock net changed relative to that
parent. The 261 clock routes differing from the frozen chip were
already present on the protected route.

Across the 18 initial cases, hold increased to **+24.878 ps** and setup
fell to **+409.944 ps**. All 42 selected endpoints passed. Their worst
hold gains ranged from 37.901 to 176.086 ps. The largest setup loss
was 764.006 ps. One endpoint unedited by this pass,
`engine.frontend._1379_/D`, went from 25.968 ps to 24.878 ps in
fast/MIN. Even identical clock wiring does not fix the parasitics.
The 122 fs miss is real under this model. We kept these results as
feedback and deferred the remaining physical checks on this variant.

`reserve-27-itf` would add 85 buffers, with three estimated site
distances beyond 300 µm. Instead, `feedback-25-01` keeps the 72
observations of the protected route and adds 18 rows of measured
feedback for the endpoints the last pass left alone. At each of
the 42 already buffered endpoints use the original value in each
extra case. This avoids counting the setup cost twice. Lean selected
the same 42 plus `_1379_` in 0.284 s. The next attempt starts from
the same protected route. Location and timing still need measurement.

`margin-02` routed in 794 seconds with no route or antenna findings.
Relative to `protect-01`, 43 signal connections changed and 53 more
nets were rerouted without changing the connections. No clock net
changed in this step. The new reserve buffers were 6.117–193.798 µm
from their destinations by placement cost. The layout has 100,094
instances and displaces a total of 746 eight-unit and 357 four-unit
decoupling cells relative to the frozen layout.

In the first 18 cases `_1379_` reached +157.867 ps hold. Against the
protected parent, the minimum hold gain on this endpoint was
131.899 ps and the maximum setup cost was 514.333 ps. All 43 new
buffers fit the assumed range. Across the entire repair sequence
11 other estimates still missed their bounds. The direct tests
showed no negative timing checks and no electrical failures.
Fast/MIN hold on `engine.frontend._1438_/D` was **+25.153 ps**.
Slow/MAX setup on `engine.frontend._1102_/D` was **+402.743 ps**.
The full logic check and the public trace passed again.

The original layout contains 31,179 `decap_8` cells and 5,676
`decap_4` cells. Their LEF widths are seven and four sites, respectively.
The change removes 6,650 of 240,957 decap sites, or 2.76% of that
footprint. Capacitance, spatial distribution and switching transients
need separate analysis. In these cases the tightest reported
capacitance was 0.2966 pF against 0.3 pF at `fanout612/X`. The tightest
slew had 482.928 ps left. Clock fanout reached the limit of eight.
The minimum pulse-width slack was 9.685965 ns.

Both earlier-input profiles gave the same 25.153 ps and 402.743 ps
minima in 18 more direct tests. Without timing assumptions on the
host, the register fixes alone cannot guarantee external timing.
In the zero-input profile the worst setup from reset fell from
924.814 ps on the protected parent to 888.615 ps here.

Across the nine stock cases, native pruning took 14.808 s and
exhaustive propagation took 86.960 s. They agreed for all 108,918
endpoint transitions. The largest absolute differences from OpenSTA
were 1.219 fs hold and 12.368 fs setup, rounded up. Twelve comparisons
exceeded 10 fs on setup. There were no sign or hold launch differences.
The controlling hold path runs from `engine.frontend._1434_/Q` through
three gates to `engine.frontend._1438_/D`. The limiting setup path
from `engine.core._2199_/Q` to `engine.frontend._1102_/D` includes
`pw_delay_4991`. The portable 126-row table replay took a median
of 4.746 ms over 15 queries, including process start.

The kernel result for edge arrivals, with all quantities in ps, is

    U + g ≤ 275.15300640  and  P − U − g ≥ 19,347.25791415.

Repeating the 36 cases under the alternate resistance rules gave
**+25.203 ps** hold and **+402.743 ps** setup overall. Neither model
reported a slew, capacitance or fanout violation. The 25 ps reserve
has only **153 fs** of headroom in the original extraction. Treat
this as an engineering pass under the named assumptions.

The uncertainty challenge found +153 fs hold and +377.742 ps
setup at 275 ps. Raising uncertainty to 276 ps produced −847 fs
hold and 16 failing endpoints, including 14 self-feedback paths.
The largest shift discrepancies were 1 fs on hold and 3 fs on
setup. Only clock uncertainty changed.

## Varying the early and late derates

The 250 ps uncertainty test subtracts a common amount. A percentage
derate has a different effect on each path. With all propagation
delays, check values and slews fixed, [the sweep](../../scripts/timing_derate.py)
reconstructs the unscaled clock and data intervals, then applies
`100 − r` and `100 + r` percent. Each result uses new native propagation,
clock credit and path selection across the nine corners. The 5% control
must reproduce both the exact graph and the stock class table.
Use the 0 ps input and 200 ps output minimums for the queries.

| Symmetric derate | Protected hold (ps) | Limiting register in frontend | Protected setup (ps) |
| ---: | ---: | --- | ---: |
| 5% | 15.150466 | `_1310_` | 434.364401 |
| 6% | 8.370944 | `_1536_` | 234.615976 |
| 7% | 1.085955 | `_1536_` | 34.867550 |
| 8% | −7.691255 | `_1586_` | −164.880875 |

Interpolating the last two **global** numbers gives the wrong crossing.
For one endpoint, mode and corner let `a,b,c` be the minima at 6%, 7%
and 8%. Each fixed path, after common-clock cancellation, varies
affinely. Its minimum over many paths can change slope. At `(7 + t)%`
for `0 ≤ t ≤ 1`, the chord `b + t(c − b)` bounds the minimum from
below. The line `b + t(b − a)` bounds it from above because some path
attains `b`. Equality of the two slopes certifies the exact value
throughout the interval.

In `derate-protect-01`, 457 hold and 490 setup triples out of 54,459
per mode changed slope. All 14 hold and eight setup triples going
negative at 8% have equal slopes. Intersecting their nonnegative
intervals puts the first hold crossing at about **7.14907%** on
`engine.frontend._1536_/D` and setup at about **7.17456%** on
`engine.frontend._1102_/D`. The former is a different-register path
from `engine.frontend._1145_/Q`. These fixed-delay model limits leave
statistical variation unquantified.

[Sensitivity.lean](../../Pinwheel/Timing/Sensitivity.lean) derives
affine slack for each path, cancels the shared clock, proves both
bounds and reduces the pass condition to the exposed triples. The
[proof generator](../../scripts/timing_derate_proof.py) checks this
condition on the measured reduced set for all rational positions in
the interval. It also challenges the claimed last passing point by
adding one to the numerator with the denominator held fixed.
The kernel rejected the false claim in both modes. The validity of
the input paths and the completeness and accuracy of the supplied
summaries remain premises.

The direct OpenSTA challenge in `dcheck-protect-01` measured all
54,459 endpoint/corner pairs at each of the four predicted rates.

| Derate | Hold (fs) | Negative endpoints | Setup (fs) | Negative endpoints |
| ---: | ---: | ---: | ---: | ---: |
| 7.14% | 66 | 0 | 6,908 | 0 |
| 7.15% | −7 | 1 | 4,912 | 0 |
| 7.17% | −153 | 1 | 915 | 0 |
| 7.18% | −226 | 1 | −1,080 | 1 |

Both limiting pins agreed with the prediction. The largest excursions
beyond the interpolation bounds were 1.147 fs for hold and 11.643 fs
for setup, rounded up. There were no sign differences where a bound
determined the sign. A different path family, clock tree, slew or
delay model needs a new analysis. The numerical resolution of this
comparison says nothing about the accuracy of fabricated delays.

For later derivatives, also include a 4% observation. For **each**
mode select the last passing whole percentage in 5–7% and the two
adjacent observations. A setup loss between 5% and 6% can coexist
with a hold limit above 7%. The first joint loss is the earlier of
the two. At each challenge, compare both sets of endpoints with
the chord and upper bound for the interval containing the test,
including endpoints that have already gone negative. The path theorem
takes the middle rate as a parameter. If a mode remains safe through
8%, report only that bound. Reject incomplete triples or a critical
chord that cannot establish equality.

With 43 more buffers, the limiting mode changed. On `margin-02`
the model predicts the first hold failure above **7.52883%** on
`engine.frontend._1438_/D` and the first setup failure above
**7.01321%** on `engine.frontend._1102_/D`. Of the 54,459 triples
per mode, 458 changed slope for hold and 481 for setup. The six
hold and eight setup triples exposed at 8% have matching slopes.
The predicted minima at 7% were +5.260013 and +2.642281 ps,
respectively. Hold improved, but the joint limit went down.

The 36 direct cases in `dcheck-margin-02` crossed setup from
+647 fs at 7.01% to −1,355 fs at 7.02%. Hold crossed separately
from +88 fs at 7.52% to −12 fs at 7.53%. Each transition introduced
one failure in that mode. Seven setup endpoints were already
negative at both higher rates. Both limiting pins matched. Across
both modes the maximum deviation outside a predicted interval was
13.413 fs, rounded up. No predicted sign changed on measurement.

## What reaches the selected slot

The [selector replay](streaming-8x4-submission-20261226.md#address-selection)
maps Pinwheel to row mux 1, block 17 in a local placement. That block
is empty in the December 25 routed shuttle control. Its [retained
archive](../../scripts/submission_parent_power.py) contains final SDFs
for the complete wrapper. The [path reader](../../scripts/timing_parent.py)
requires the matching selector wrapper, the published archive digest
and three specific SDF hashes. It reconstructs positive-unate paths
from pad 49 (clock), 48 (reset) and 40–47 (data) through the controller
and the selected mux. Every path contains six cells and six wires
ending at the currently unloaded AND output. The reader rejects a
changed pad, gate, direction, block or populated output.

As a stress, align transitions at the external pads. Subtract the late
rising clock from early data at the same parent PVT. For the opposite
bound, subtract the early clock from late data. The SDF uses integer
ps. Allow 6 ps per path for rounding twelve terms. Repeat with a further
5% early and late scaling on the **parent** delays. Pair each of the
three parent cell corners with all three macro extraction cases.
Hold the macro at 20 ns with 250 ps uncertainty, the stock 5% derates,
4 ns maximum delays and 200 ps minimum output delay.

For example, at the fast corner the rising clock sum spans
1,904–1,982 ps and the early falling data sum at bit 0 is 1,578 ps.
Before the extra spread, an aligned pad transition could therefore
appear at the mux output 416 ps before the clock, including rounding.
With the extra spread the estimate becomes 594 ps. Testing a zero
arrival **at the macro** alone does not cover this projection.

The 45 OpenSTA cases in `pads-protect-01` use two driver models.
The baseline drives clock and data with `buf_4`. The mux sensitivity
uses the selected AND2 from A to X for clock and data and a `buf_2`
for enable. “Both” applies the earlier estimate to both polarities.
“Split” constrains rising and falling transitions separately.

| Parent spread | Model | Pad offset | Worst hold (ps) | Failing endpoints |
| ---: | --- | ---: | ---: | ---: |
| 0% | Baseline, both | 0 ps | −185.041 | 32 |
| 5% | Baseline, both | 0 ps | −416.009 | 480 |
| 5% | Baseline, split | 0 ps | −416.009 | 145 |
| 5% | Baseline, both | 500 ps | 15.150 | 0 |
| 5% | Mux, split | 500 ps | 15.150 | 0 |

Against a 50 ps input target, the class table selected a 500 ps
shared launch offset in 50 ps increments. An offset beyond 2,535.4 ps
would exceed the projected 4 ns maximum on at least one channel.
The measured input floor at 500 ps was +83.991 ps on reset with the
baseline driver and +60.564 ps on data bit 0 with the mux driver.
Setup stayed at or above +434.266 ps. The baseline translations
agreed to 1 fs. This result assumes the launch guarantee applies
to **reset as well as data**, including host skew and jitter.

The control supplies neither a pad-to-Pinwheel route nor a host
contract. It lacks the last wire and actual macro load. Pad slew,
board launch, correlation, mux selection and power-up remain assumptions.
The output test keeps the earlier macro requirement without a projected
return path. This calculation concerns a selected, enabled slot.

### How to test the host contract

The second projection keeps all five profiles above. It also measures
the mux driver with zero launch offset for both interpretations of
polarity and with the common offset for the earlier of the two edges.
For each driver, check the change in worst per-input hold as the
launch moves while the maximum stays fixed. Include zero shift on
enable. Check that all setup values stay fixed to within 5 fs.

Take the four zero-offset stressed profiles. Each has nine cases and
nine input channels. In each of the 324 rows let `h` be the **measured**
hold slack, and `r` the 4 ns input maximum minus the latest projected
arrival from the pad. For nominal launch `d`, early or late error up to
`j` and a desired hold reserve `g` on those inputs, require

    max(−h) + g + j ≤ d ≤ min(r) − j.

The [launch certificate](../../scripts/timing_launch.py) passes the
signed integer observations to `Closure.joint`. Its second coordinate
is the room left under the input contract. Applying `joint_robust` to the effect
`⟨d − j − g, d + j⟩` proves both directions for all integer fs choices.
The negative control relaxes the lower bound by 1 fs. A separate check
requires the actual setup, electrical and pulse checks to pass. Other
launches, including enable and register feedback, still need the
complete timing check. A negative lower bound allows an early launch
within this projection.

For `margin-02`, testing all 72 cases exposed a stricter input
requirement than the pilot. All cases used the specified 200 ps
minimum output delay. Setup stayed above 402.6 ps. There were
no electrical violations. The paired offset changes agreed with
the prediction to within 1 fs.

| Parent spread | Driver, polarities | Launch (ps) | Hold (ps) | Failing endpoints |
| ---: | --- | ---: | ---: | ---: |
| 0% | Baseline, both | 0 | −185.086 | 29 |
| 5% | Baseline, both | 0 | −416.009 | 459 |
| 5% | Baseline, split | 0 | −416.009 | 135 |
| 5% | Mux, both | 0 | −451.934 | 883 |
| 5% | Mux, split | 0 | −439.495 | 461 |
| 5% | Baseline, both | 500 | 25.153 | 0 |
| 5% | Mux, both | 500 | 24.694 | 0 |
| 5% | Mux, split | 500 | 24.694 | 0 |

The kernel bound for the nine channels is
**451.934 + g + j ≤ d ≤ 2,535.400 − j** in ps. Bit 0 controls
the left end, bit 5 the right. With 100 ps of jitter and an input
reserve of 25 ps, use 576.934–2,435.400 ps. The internal path
to `_1438_` has only 24.694 ps under mux drive. A 25 ps **chip**
reserve cannot follow from this input-only certificate.

### Removing the minimum output delay

The fixed-arc table also predicts a failure when the minimum output
delay falls from 200 ps to zero. With all minimum inputs at zero the
protected design predicts −80.018498 ps on `ena → uo_out[5]` and
−69.848401 ps on `rst_n → uo_out[5]`. Both signals also drive the
register initialization tree. The worst setup slack from reset to a
register is 924.814 ps, compared with 7,245.028 ps to an output.

The [output experiment](../../scripts/timing_output.py) changes just
this minimum in three measurements. The first starts with zero input
minimums. The others start with stressed pad arrivals on both edges
with baseline and mux drivers. Compare each result with its corresponding
200 ps output measurement. All 12 timed outputs should lose 200 ps of
hold. Every register hold and every setup check should remain unchanged.
The original five-profile pilot only has the first two comparisons.
This is a separate return-path stress. The selected slot's loaded
return path is unavailable.

In `output-protect-01`, all 12 outputs failed hold when both macro
minimums were zero. The worst direct result was −80.019 ps on
`ena → uo_out[5]`. With projected pad arrivals the worst was
−616.009 ps from reset to the same output. The largest discrepancy
from the predicted 200 ps shift or zero shift was 1 fs. The worst
register slack was −363.041 ps. Output-only repair cannot fix that.

For a derivative with passing registers, screen all 12 outputs together.
Consider matching depths of zero, one or two noninverting delays after
the final AND gates. Use the same one-stage hypothesis and a 25 ps
reserve on both checks. Preserve both original control fanouts, the
register-side initialization gate and the terminal names and shapes.
Equal depth does not guarantee equal arrival time or a safe bus
turnaround. Check the data and output-enable relationship separately
before using a bidirectional bus.

### Testing zero launch offset with on-chip delays

The [input screen](../../scripts/timing_ingress.py) varies the delay
chain ahead of each original data buffer and the reset input buffer.
[Reset](../../src/tt.sv) feeds initialization at the clock and also
gates outputs combinationally. Check both register and output paths.
A host guarantee on raw inputs would need to hold in actual operation.
The [asynchronous sampling question](streaming-8x4-raw-input-capture-20261203.md)
remains independent. The screen keeps clock, enable, die size and interface
fixed. It uses a 50 ps reserve on data, 25 ps on reset and a separate
estimate at each PVT. The reset path has just 924.814 ps of setup room
in the first projection. Its proposed long and short delay cells have
an estimated combined gain of 300, 660 and 420 ps at fast, slow and
typical, with 895 ps of setup cost. A long data stage uses 210, 485
and 305 ps for gain and 1,200 ps for cost. Recompute the screen
before making any edit.

The preliminary `pilot-ingress-01` included one **derived** driver
profile obtained by subtracting the 500 ps offset from input hold.
It selected ten data stages and the mixed reset pair. That pair had
just 0.202 ps and 4.814 ps of estimated headroom above the targets.
Actual route requests require direct zero-phase measurements from both
drivers. The preliminary screen cannot authorize a route.

### Separate the reset destinations

`pads-margin-02` adds a directed launch probe to every test. From
`rst_n`, collect one minimum and one maximum for each of 6,037 D
inputs and 12 outputs. The other two D inputs take external data.
Require both inventories and check the recombined worst slacks
against the independent whole-port measurements to within 5 fs.
In fast/MIN with the earlier baseline edge, the reset path to a D
pin missed hold by 243.965 ps, the output by 274.798 ps. Their
slow/MAX setup margins were 888.615 and 7,224.684 ps. The second
destination has much more room for a separate delay.

The [reset trial](../../scripts/timing_reset.py) keeps the measured
design and interconnect, including coupling peers. It inserts a
small chain before the original input buffer in a copy of the
netlist. Each **new** wire has an estimated 1 fF and 13 Ω at
fast/MIN or 3.1 fF and 50 Ω at slow/MAX. These are rounded from
nearby bit 0 segments. A control with no change reproduced the
original input observations. Eight chain models and the control
each ran at both corners. D1, D2 and D3 refer to `dlygate4sd1_1`,
`dlygate4sd2_1` and `dlygate4sd3_1`, and B to `buf_1`.

| Chain | Estimated fast hold gain (ps) | Remaining slow setup (ps) |
| --- | ---: | ---: |
| D3, D1 | 323.918 | −8.878 |
| D1, D3 | 323.640 | −8.630 |
| D2, D2 | 249.876 | 204.166 |
| D3, B | 274.566 | 125.889 |
| B, D3 | 273.774 | 129.067 |
| D3, B, B | 311.798 | 12.728 |
| B, D3, B | 310.994 | 15.897 |
| B, B, D3 | 311.020 | 15.888 |

The register-only screen can use D3, B after reproducing the
estimate. Assume at least 270, 650 and 390 ps gain and at most
800 ps cost. The typical value is an interpolation. There is no
placement guarantee. Require the actual routed reset, output and
enable paths to be rechecked. The original joint screen remains
available to expose any unmet output requirement.

### Price the remaining delays at the registers

The four zero-offset stressed profiles exposed a second issue.
The directional mux driver measured −267.906 ps to
`engine.core._4621_/D`. The earlier edge on both polarities
gave −317.899 ps to that pin. Both the original and register-only
screens rejected an input-only solution under the stated estimates.

For each D reached from reset, add the D3, B estimate at the
matching PVT. Preserve any tighter observed hold from enable or an
internal launch. Bound setup by the minimum of three quantities,
the original endpoint setup, reset-only setup minus 800 ps, and
the least setup left on **any** input channel after its stages.
This deliberately charges even unrelated data paths. Check the
same private-cell catalogue as in the compact route with a 25 ps
target. Other internal paths masked by a worse input launch may
become critical. Always repeat the full measurement.

`ingress-leaves-02` evaluated 6,037 pins across 36 cases in
0.119 s of native screening. It kept 6,016 and selected 18 buffers
and three D1 delays. Four buffers have the tighter 500 ps setup
cost estimate. The 21 choices include `_1438_` and 20 pins for
reset hold. They supplement ten D3 data stages, on bits 0, 1, 2,
3, 4 and 7 with counts 3, 2, 2, 1, 1 and 1, plus D3 and B on
reset. Each additional local delay must split a private D net.
The worker and independent DEF and Verilog checks preserve the
entire previous netlist outside these edits.

### Physical result of the input and D pass

`launch-01` completed in 754 seconds. The detailed router's four
iterations ended at 83, 16, 14 and zero violations. There were no
antenna findings. Independent readback confirmed the planned cells
and 33 new signal nets. Of the 35 changed preexisting signal nets,
28 changed their terminals. No clock net changed relative to
`margin-02`. The longest new local D connection had a placement
cost of 145.903 µm. The reset pair was 5.723 and 3.567 µm from the
original buffer pin by the same metric. The full layout now contains
100,194 instances. It displaced 6,957 decap sites, 2.89% of the
frozen footprint. Logic equivalence, initialization, the public
trace and the six rejection controls all passed.

With the original extraction, all four profiles passed. The limiting
stock and early-input slacks were **+25.212 ps** on
`engine.core._0653_/D` for hold and **+133.062 ps** on
`engine.core._2918_/D` for setup. The corresponding original-constraint
results were +88.658 and +799.496 ps. The stock setup path from
reset consumed 755.553 ps relative to its parent. The estimate had
been 762.726 ps. At the zero macro input minimum, the direct worst
reset hold was +408.430 ps to `uo_out[5]`. Applying the baseline
fast parent displacement of −404.950 ps leaves just +3.480 ps at
that output, even with the 200 ps minimum.

The main measurement counts **net** effects on 5,217 distinct
repaired register inputs, charging each additional D stage against
its own source design. All hold-gain floors held here. There were
899 misses on the setup-cost side, up from 11 on `margin-02`.
Adding the shared input stages changes thousands of paths. For
4,430 of the 5,196 previously repaired D pins that did not get a
new leaf, the loss in worst setup relative to `margin-02` was within
0.25 ps of the loss at reset. Thus the cost miss count alone cannot
measure individual buffer prediction quality.

On the new graph, fast and exhaustive propagation agreed on
all 108,918 endpoint transitions in 14.850 and 91.095 s respectively.
Across stock, early and edge
profiles the maximum magnitude of the difference from OpenSTA
was below 1.138 fs for hold and 11.223 fs for setup. The edge
query took a few milliseconds after building the partitions.
Its proved limits were 275.21236765 ps of total uncertainty
and reserve, with a minimum period minus that charge of
19,616.94274025 ps. The fixed-path-delay derate sweep gave
separate limits of **7.54903% hold** and **5.76686% setup**.
The latter was the reset path to `engine.core._2918_/D`.
These are predictions for this intermediate route.

The 72 direct pad projections now passed, including both drivers
at zero launch offset. The earlier fast baseline estimate for
`rst_n → uo_out[5]` matched the measured **+3.480 ps**. With
the mux driver the result was **+6.301 ps**. This still assumes
the 200 ps output minimum. At the register inputs the mux driver
left at least +25.093 ps overall and +33.261 ps from reset.
The minimum on a data launch was +120.250 ps on bit 6. Setup
stayed at or above +133.062 ps in the baseline model and +347.844 ps
in the mux model. Delaying all nine projected launches by 50 ps
confirmed the predicted change within 1 fs. The next test removes
the 200 ps output allowance before deciding how to change outputs.

The [input feedback check](../../scripts/timing_ingress.py) reconstructed
the original selection and compared 36 pairs of observations. The 756
setup estimates for the 21 selected D pins all held. Reset setup met
the estimate in all 217,332 comparisons. For reset hold there were
31,001 shortfalls, all at the slow corner, by at most 15.449 ps.
The fast and typical gains exceeded their estimates by at least
2.404 and 8.877 ps respectively. The smallest setup residual on
unselected D pins was −41.032 ps. There were 1,914 misses on
163 such pins, all slow. All 288 estimates of data input hold
were met. The two channels without a new input stage, bits 5 and 6,
lost up to 105.727 and 103.139 ps of setup respectively. Their
72 misses expose the effect of rerouting on nominally untouched
launches. Use the actual measurements for the next selection.

### Output repair and receiving load

Removing the output minimum on `launch-01` failed **all 12 timed
outputs** with zero input minimums and with each stressed pad model.
The worst results were −79.079 ps from enable, −196.520 ps from
reset for the baseline driver and −193.699 ps from reset for the mux
driver. All three ended at `uo_out[5]`. The measured change was
within 1 fs of the prediction across 27 cases. Register checks
remained positive with a +25.093 ps floor.

With a 25 ps reserve the bank needs 221.520 ps gain and allows
6,436.711 ps setup cost. The 210 ps single-stage estimate falls
11.520 ps short of that target. Two D3 stages per output would
provide an estimated 420 ps gain for at most 2,400 ps cost. The
[output worker](../../scripts/timing_output_cells.py) applies this
selection after each of the existing 12 AND gates. The logical
functions and terminal shapes must stay the same.

The [load test](../../scripts/timing_load.py) uses both December
archives. The top SPEF contains 1,224 measured connections from
51 user blocks to their muxes. Each has one 2.0497 Ω segment and
0.300399–0.309406 fF reported capacitance. Check every named output
against the 24-bit packing and the occupied block. Block 17 on
branch 1 is absent. On the archived mux itself, read the 12 timed
return nets beginning at `um_ow[408]`. Each drives A1 on a
`mux4_1` and A on an `antennanp`.

For each PVT use the minimum and maximum rise or fall capacitance
range endpoints on both receivers. Add the extreme observed top
link capacitances and the ground capacitance of the corresponding
mux net. Charge zero coupling on the light test and twice the
extracted coupling on the heavy test. Round outward to integer aF.
The resulting loads across ports and corners range from **4.135 to
12.615 fF**, compared with the uniform 6 fF test. Apply both
sets to the zero-output scenarios with both drivers, all nine
corners and both resistance models. Require the MAX control to
match and the changed loads to reach every port. This is a lumped
load experiment. It omits the drop and delay through those wires,
correlation, receiving logic delay and all subsequent timing to
the external pad.

### Routed output bank

The final output pass `return-01` took 752 seconds and added **24
D3 stages**. The new cells' placement costs were 5.773 to 30.313 µm.
The router ended its iterations at 9, 7, 7 and zero violations. No
antenna violation remained. Compared with `launch-01`, 15 existing
signal nets changed, 12 of them at their terminals, and 24 were
new. No further clock net changed. The result has 100,212 instances
and 46,278 nets. Cumulative delay and buffer additions relative to
frozen are 5,052 B, 175 D1 and 54 D3, plus three antenna cells.
It displaces 822 eight-unit and 362 four-unit decap cells, 7,202
placement sites or 2.99% of the frozen decap footprint. This is a
material change for power review.

All 4,293 initial hold violations by endpoint were repaired at the
stock settings. The 5,217 distinct repaired register pins met the
25 ps target. There were 925 deviations from the cell model. Use
the re-extracted measurements to assess this route. With the
original constraints the worst hold and setup were +88.658 and
+791.303 ps. Stock, early and zero input minimum cases each gave
**+25.212 and +125.031 ps**. Compared with the input pass the
worst setup lost another 8.031 ps. At zero input minimum the
reset path held by at least +511.429 ps with the usual output
minimum. These profiles do not include the earlier parent launches.

The ITF-based resistance alternative gave +25.203 and +125.031 ps
at stock, early and zero input minimum. With the original constraints
it gave +88.648 and +791.303 ps. The second model changes two of the
three wire corners. All 72 macro cases passed. At 250 ps uncertainty
and 5% macro derating the two driver models also passed all 72 pad
cases, still with a 200 ps output minimum. The projected phase from
the baseline driver was zero, so its offset controls repeat the
aligned cases. The bank of 6,039 registers and 12 outputs had
minima of +25.092 ps for hold and +125.031 ps for setup.

In the 324 projected input checks the earliest and latest bounds on
a common launch were −32.495 and +2,535.400 ps. Reset into
`engine.frontend._1132_/D` at fast/MIN on the mux driver controlled
the early side. Bit 5 on the slow corner controlled the late side.
A ±100 ps error with 25 ps reserve would require a nominal launch
between +92.505 and +2,435.400 ps under those input assumptions.

GDS export, eleven extra enclosure rules and antenna checks passed.
The transistor comparison matched all 40 circuit pairs. Both rails
connected to all 200,424 expected internal supply terminals.
The reference CDL and layout have distinct identities from earlier
candidates.

| `return-01` file | SHA-256 |
| --- | --- |
| Filled ODB | `42e97d32386b3d7828a9fda5120c086c8567950e8f847872fcd2e150fb132fb5` |
| Implemented Verilog | `58c11f157e81eb7e5ce0cf4a7a076e9a92e38c53df6d449f0aca392fc90b1b32` |
| Reference CDL | `6b98e19c526b2a17fdd88e107e8ebc6cfa73499d4fb84abe35b5e198546e60d5` |
| GDS as exported | `6ebe1260a1dce76277d3a2f94f1a257039708b2fd1d0715999996276f0fbb5e7` |
| GDS after timestamp normalization | `aed3706d49dd1f2c344ab1a4bb492261608275eef33a0f88ff7fefde36ac650d` |

### Checking the first bank graph

The SDF adapter stopped during `cert-return-01`. Across the nine
SDFs there are five rising output-wire records whose early number
is one printed unit above the late number. One example at slow/MAX
is `pw_output_0_1/X → uio_oe[0]`, 0.004180949 and 0.004180948 ns.
That discrepancy is one attosecond. For this case use the smaller
number as the early bound and the larger as the late bound before
derating. Keep both raw integers in the receipt. This can only
widen the range on those final wires. The first adapter rejected a
larger inversion, negative increment, reversed cell arc or reversed
internal wire. See the second bank below for the revised wire check.
These tests do not establish the cause of the discrepancy.

The second replay, `cert-return-02`, recorded three such pairs on
slow/MAX, one on typical/MAX and one on fast/MIN. Native and
exhaustive propagation matched on every extremum and launch in
108,918 transition cases. Compilation took 17.26 s, pruned traversal
14.55 s and exhaustive traversal 85.25 s. Against OpenSTA there
were zero sign differences. The largest stock differences were
1.4303 fs for hold and 11.79085 fs for setup. Of the 54,459 setup
results 21 differed by more than 10 fs.

The critical stock hold path is falling data on the self-loop of
`engine.core._0653_`. The path goes from Q through the A0 arc of
`_5895_._207_`, the B_N arc of `_5896_._143_` and `pw_delay_437`
to D. The buffer alone contributes 35.999 ps to this early path.
The common clock correction is 71.070 ps. Moving the clock at
that flop cannot change this self-loop's nominal skew. The setup
limit belongs to a different path from reset to the rising data
input of `engine.core._2918_`.

The launch-class pass took 36.875 s. The nine-corner fixed-arc
query took 5.255 to 9.628 ms, median 5.458 ms over 15 calls. At
zero minimum input delay and the 200 ps output minimum the kernel
verified **U ≤ 275.21236765 ps** and **P − U ≥ 19,624.97342045 ps**
before reserve. The limits apply only to those fixed arcs and
constraints. The direct measurements round differently.

In `limit-return-01` the direct challenge at 275 ps uncertainty
held by 212 fs and set up by 100.030 ps over the nine corners.
At 276 ps hold reached −788 fs on the predicted self-loop.
Fifteen endpoints went negative, 14 on feedback paths. No setup
endpoint went negative. The shifts differed from the expected
ones by at most 1 fs for hold and 3 fs for setup. Only 212 fs
would remain above a 25 ps target at the 250 ps setting here.

Removing the output minimum on this route gave +411.724 ps worst
output hold at zero input minimum, +293.565 ps with the baseline
pad stress and +296.259 ps with mux stress. All three were at
`uo_out[5]`. The register floor was +25.092 ps. No further output
stages were selected.

### An independent select ordering check

An output can meet its own setup and hold requirements and still
give a peer an unintended select. In the four-upload demonstration
the only joint data and enable change on a given pin is edge
15,288. SPI starts with both the internal level and the output
enable of active-low select rising. If the driver enables first,
a peer could see a brief low. The ordinary settled replay cannot
observe a subcycle pulse. Board pull-ups and downstream delay matter.

The [host experiment](../../scripts/timing_select.py) changes
`idle_levels` from 0 to 4 on the preceding I²C COMMIT. Leave
`idle_enabled` at zero. Recompute the frame CRC. The code checks
the entire I²C program and decodes the whole sequence of requests
before and after. All program words, other frames and peer stimuli
stay the same. The internal level now rises at edge 13,006. Enable
rises 2,282 cycles later and select goes low one cycle after that.

Replaying all 22,323 samples against the RTL and the repaired gate
netlist gave identical revised traces. Against the original, the
only output change was the disabled internal level at edge 5,670
and edges 13,006–15,287. Sampled wire values, enables and captured
inputs were unchanged throughout. This workaround depends on the
demonstration's upload order. It does not establish safe startup
for an arbitrary program. No public example or RTL changed.

For the two rising transitions in the macro's nine stock graphs
the output-enable path was later than the data path by 31.391
to 106.136 ps with matched derates. Combining the early enable
and late data from the same corner gives differences as low as
−404.508 ps. Thus the matched-derate ordering cannot establish
safe operation at the select input. These estimates stop at the
macro boundary. They do not imply an observed glitch.

### An extra 100 ps of host launch tolerance

Try **±100 ps on data and reset around zero nominal offset**
while retaining 25 ps of margin. These are engineering targets.
No board data or organizer requirement motivates the particular
choice of 100 ps. On `launch-01` a projected reset path held by
+33.261 ps. An advance of 8.262 ps could consume that reserve.

Start again from `margin-02` to avoid charging the earlier edits
twice. Take all 36 aligned cases for both stressed drivers and both
polarity choices. Move the reset and data minima earlier by 110 ps.
The extra 10 ps is an allowance for routing changes. Keep 4 ns as
the latest arrival. Check data channels for 50 ps reserve and D
pins for 25 ps. On each D charge the extra shift to reset alone.
An internal or enable path cannot speed up when an external data
pin changes earlier. All paths including those with a previously
hidden launch must be retested.

`ingress-jitter-01` could not cover 30 D pins. On `return-01` the
derated D3 timing arcs on inputs and outputs spanned 230.218 ps
early to 840.778 ps late across the nine SDFs. Test a D3 on a
private D net with first choice of a nine-site gap. Try a net
gain of 190 ps and a cost of at most 950 ps. The arcs alone cannot
bound changes to the preceding load or route. Keep this assumption
separate from the original cell catalogue.

`ingress-jitter-02` checked the same 6,037 register destinations
in 0.133 s. It kept 5,887. Lean selected 60 B including one
priority buffer, 52 D1, eight D2 and 30 D3. Each selected net on
the parent DEF has one driver, one D input and no boundary port.
For the D3 selections the largest required gain was 182.899 ps
and the smallest setup allowance was 964.408 ps. This leaves only
7.101 and 14.408 ps above the estimates. Compared to `launch-01`,
add one D3 to each of bits 1 and 6. Keep D3 then B on reset.

The [early launch challenge](../../scripts/timing_load.py) moves
both polarities on all nine inputs 100 ps earlier in each loaded
case. First reopen the aligned run, check that the equally late
perturbation fits the 4 ns maximum and save the predicted minima.
Each affected input's minimum must move by that amount. Enable
must stay unchanged. If a D pin or output was already controlled
by a data or reset input, the shift there must be exact too.
At any other pin a different path can become critical. Bound its
hold loss between zero and 100 ps. Require setup to stay unchanged,
allow 5 fs of reporting differences and repeat all electrical and
pulse checks.

### The wider input experiment

`jitter-01` completed in 844 s. Consecutive detailed routing passes
ended at 675, 109, 96, 2, 2 and zero violations. Antenna checks
were clean. Independent DEF readback found 164 new signal nets and
229 changes on existing nets relative to `margin-02`. Of those,
158 nets changed terminals. Two clock nets had different routing
records but retained their terminals. The longest new D placement cost was 208.663 µm.
Despite placement priority, the most distant D3 had a placement
cost of 138.363 µm. D3 at `engine.frontend._1132_/D` had a cost of
42.357 µm.

This stage has 100,518 instances, 46,385 nets and 8,243 displaced
decap sites. Equivalence on all 6,039 state bits and 24 outputs,
initialization and the original public wire trace passed. All
5,296 distinct repaired D pins met their target. The total number
of cost or gain surprises was 1,087. These include the cumulative
effect of shared input stages. On the 30 D3 leaf pins the minimum
net hold gain against the parent over the first 18 cases was
233.651 ps and the least remaining setup was 140.213 ps.

Across the 36 primary cases the original-constraint minima were
+88.658 and +761.903 ps. The stock, early and edge profiles each
gave **+25.212 ps hold and +95.428 ps setup**. This is 37.634 ps
less setup slack than `launch-01` before either output repair.
The zero-input-minimum reset path to an output still had only
408.398 ps of hold with the original 200 ps minimum output delay.
The output repair remains a separate decision.

In `cert-jitter-01` both propagation methods agreed again for
108,918 transition cases. The largest differences from OpenSTA
were 1.35365 fs on hold and 13.4437 fs on setup. There were 41
setup differences over 10 fs and zero sign differences. Compilation,
pruned propagation and exhaustive propagation took 17.796 s,
14.683 s and 87.105 s respectively. Launch-class compilation took
37.797 s. A native query took 4.562 ms at the median. With zero
input minimum and 200 ps output minimum the kernel verified
U ≤ 275.21236765 ps and P − U ≥ 19,654.57718070 ps. The controlling
paths were still the self-loop of `_0653_` and reset into
`_2918_` in the core.

Across the four stressed zero-offset pad profiles reset reached
a D pin with at least **+144.509 ps** hold. The worst destination
was now `engine.frontend._0661_/D` on the mux driver with both
polarities early. For data the minimum was +208.356 ps on bit 7
to `engine.frontend._0232_/D`. The shared delay estimates had
no reset or data hold misses at the measured register destinations,
or setup misses at the 150 selected leaves. They still missed
2,372 reset setup estimates at 456 pins and 2,560 setup estimates
at 299 unedited pins. At the inputs, 60 setup estimates on three
channels were optimistic, by as much as 683.642 ps on bit 5.

Under the baseline driver with projected early launches `uo_out[5]`
held by only 3.448 ps. The zero output minimum tested in
`output-jitter-01` exposed −78.972 ps from enable at zero input
minimum, −196.552 ps from reset with the stressed baseline driver
and −193.409 ps with the stressed mux driver. The measured shifts
differed by at most 1 fs from the predictions. Twelve outputs
failed under both projected drivers. Register hold remained at
least +25.212 ps. The bank screen again called for two stages on
each active output.

### The second output bank

`aperture-01` added the 24 D3 stages to `jitter-01` in 733 s.
The successive route totals were 17, 6, 6 and zero violations.
OpenROAD reported zero antenna findings. Fifteen previous signal
nets changed, 12 with changed terminals. There are 24 new nets
and no further clock route change. Relative to frozen the design
has 262 changed clock routes, 3,613 shared-high reassignments
and 914 donors. The worst estimated total donor load is 0.0902921 pF.
The new totals are 100,527 instances and 46,409 nets. The placement
consumes 8,478 decap sites, or 3.52% of the earlier footprint.
This counts 994 large and 380 small decoupling cells. The new signal
cells are 5,094 B, 224 D1, eight D2, 86 D3 and three antenna diodes.

The first 18 cases passed, with **+25.212 ps hold and +82.544 ps
setup** at stock and +88.658 and +747.455 ps under the earlier
constraints. All 5,296 edited D pins met the requested reserve.
The aggregate effect comparison still had 1,151 misses. Electrical
checks passed. The complete logic check and both public and
preloaded-select replays passed. The geometric rail checks covered
201,054 cell terminals plus both boundary terminals. The eleven
additional enclosure checks passed.

There are six reversed extrema in the nine raw SDFs, all on final
output wires. Five differ by 1 as. The falling wire from
`pw_output_7_1/X` to `uo_out[1]` at slow/MAX reads 0.002189279 ns
early and 0.002189277 ns late, a difference of 2 as. This exceeds
the first adapter's absolute limit. Require the matching final D3
instance, pin index and output port. Take the hull of the two
printed delays only when the difference is at most **both** one
part per million of the smaller value and 0.01 fs. These thresholds
are engineering choices. Reject all other reversals. There is at
most one such arc on a path. The largest widening in this run
is 0.0021 fs after a 5% derate. No slack tolerance was added.
All nine `return-01` graphs and audit rows rebuilt identically
with the revised check.

The additional 18 input tests reproduced the stock minima. With
the macro input minimum set to zero, hold at reset was +625.961 ps,
at enable +349.576 ps and at the tightest data input +443.282 ps
on bit 4. The public replay and the preload test both matched,
again with 2,282 cycles of preparation before select enable.

On the nine graphs the two traversals agreed on all 108,918 checks.
Native hold differed by at most 1.3193 fs from the direct timer
and setup by at most 11.89705 fs. Thirty-six setup comparisons
differed by over 10 fs. All signs matched. Compilation took 18.345 s,
propagation 14.945 s and exhaustive checking 89.040 s. Preparing the
launch-class table took 38.307 s. Fifteen budget calls took 4.553 to
5.932 ms each, median 5.041 ms. The kernel checked U ≤ 275.21235530 ps
and P − U ≥ 19,667.45920350 ps with the zero input and 200 ps
output minimums. The five-cycle peer calculation with a 25 ps
reserve gave 31,962.26849325 ps for return and required stability
through 59,365.21306150 ps from launch at the raw interface.

The alternate resistance cases had minima of +25.203 ps hold
and +82.544 ps setup. With the pad projections, all eight profiles
across three RC and three PVT cases reached +25.212 ps hold and
+82.544 ps setup or better. The smallest pulse-width slack was
9.645689 ns. The limiting hold input was reset to
`engine.frontend._0661_/D` at +146.894 ps with the mux driver
and the earlier of the two stressed polarities. The limiting data
input was bit 7 at +206.490 ps. Bit 5 permits the least late shift.
The common launch interval with a 25 ps reserve and ±100 ps error
is **[−21.894, +2,435.400] ps** over the 324 input observations.
The first output bank had required at least +92.505 ps. This
comparison covers the inputs. Recheck the load and the other
endpoints before using this interval for the chip.

With zero minimum output delay, the worst output hold was
+408.228 ps for the macro test and +291.157 and +294.408 ps
for the two pad drivers. All three occur at `uio_out[1]`. Enable
controls the first, reset the other two. The 200 ps change in
constraint matched the measured response within 1 fs across
these 27 cases. No additional output cells were requested.

| `aperture-01` file | SHA-256 |
| --- | --- |
| Filled ODB | `bc07e460292c2b48c228b90487134bd4cc91a4837e004a9216710fcf52a2c516` |
| Implemented Verilog | `db284050ddc1edb2179f33f7889379a68e6147d5da4805b1b62d51299d6e82a3` |
| Reference CDL | `1477c713dbe7ebaf3f166f97211e2ea5c04c6841fac2a05b733d2dad001e2a3c` |
| GDS as exported | `01ffbe784579e1e86a7c9500aa2254cbb1ab6d78e9bca9b42cf72e8b73ca87b7` |
| GDS after timestamp normalization | `c983785a9386d96c247156b23169483e6d5286627e847b9509acd9c9dfb3309f` |

### A speed change that can survive a hold check

The extra input stages cost setup. To look for a way to recover
that margin, increase the macro derate to 6% on the measured graph,
with 250 ps uncertainty, 20 ns period and the 4 ns input and output
maximums. On `jitter-01` the slow/MAX graph predicts nine negative
setup endpoints. Four are in the core and five in the front end.
The worst reset path to `engine.core._2918_/D` misses by 78.470 ps.
The worst internal one runs from `engine.core._2199_/Q` through
the front end to `_1131_/D` and misses by 55.113 ps. The output bank
does not address either path.

The worst reset path includes two slow buffers `fanout4280` and
`fanout3689`, each taking over 1.2 ns at slow/MAX with 5% derating.
Both also lie on paths from reset to early captures. Instead test
two later signals, `fanout1114` on the core path and `fanout27` on
the front end path. Their late delays in the same corner are 562.5
and 633.5 ps. Both have a single ordinary filler on their immediate
left. Changing the buffer from strength 1 to 2 requires one extra
480 nm site. That gives a concrete placement hypothesis before
trying a new route.

The extra output bank and new routing moved slow/MAX setup to
−91.51041920 ps at 6%. On this `aperture-01` graph there are now
ten exposed setup pins, five in each group. Hold stays positive
at +16.26917372 ps. The calculated first crossings at the macro
edge are below. The hold limit on both variants comes from CRC
capture at `engine.frontend._1439_/D` at fast/MAX. The setup limit
is the same reset path to `_2918_` at slow/MAX.

| Candidate | Hold crossing | Setup crossing | Exposed hold / setup pairs |
| --- | ---: | ---: | ---: |
| `return-01` | 7.54899% | 5.72016% | 3 / 2 |
| `aperture-01` | 7.53469% | 5.47423% | 3 / 10 |

#### How two propagations suffice

In a group of paths let H and S be the ordinary worst hold and
setup slacks. Leave paths using a selected cell unchanged. Add an
artificial K to the delay of every other path. Let A and B be the
two slacks computed on that marked graph. Suppose each selected
path gets faster by E on the early side and F on the late side.
For 0 ≤ E, F ≤ K the exact new minima are

    hold  = min(H, A − E)
    setup = min(S + F, B + K)

For example, the marked hold value considers unselected paths
after adding K. Subtracting E cannot make those paths any worse
than the originals already in H. On setup the B + K term restores
the unselected paths while leaving selected paths no worse than
in S + F. Either winner can change. The same calculation gives
tight guarantees against all path changes allowed by a maximum
early loss E and minimum late gain F, if bypasses cannot get worse.
That last premise needs physical measurement after an edit.

The [adapter](../../scripts/timing_cut.py) places both output
transitions of each selected cell, their descendants and all
sinks on side 1. Other data vertices are on side 0. All starts
must be on side 0. Each selected arc must cross the cut. Add K
to both delay bounds of all other crossing arcs. No edge can go
back. The [Lean proof](../../Pinwheel/Timing/Cut.lean) derives
exactly one crossing per complete path from this local condition.
It proves the formula, the robust pass criterion and its reduction
over multiple rows. The graph adapter checks the local equations.
Native Lean propagates the modified graph. The kernel checks the
aggregation of the exported rows and rejects a one-unit overclaim in
each of four groups. This composition still depends on the graph
and its class summaries representing the actual constraints.

Set K to 4 ns. On each of nine graphs at each of two derates,
use the 14 launch and destination classes. Check zero macro
minimums and data and reset launched 100 ps before the earliest
stressed parent projection. Keep the earlier of these two input
bounds, the 5% parent spread, the baseline input driver and 6 fF
output loads. Check that the equally late change still fits 4 ns.
Test a 200 ps maximum early loss and a 120 ps minimum late gain
at slow, requiring no late gain elsewhere. Require 25 ps slack at
5% and nonnegative slack at 6%. The stronger driver is an experiment.
Neither its slew effects nor a reroute are captured by these numbers.

In `cut-return-01` 30,392 arcs carried the probe. At slow/6% the
estimated minimum gain required is 48.58231214 ps, with a bypass
setup bound of 195.25713260 ps. But the reset hold for the earlier
launch is +6.479042 ps at 5% and −12.22826620 ps at 6%. Even zero
early loss on the selected paths cannot pass. Preserve this result as
a rejection control. The `return` projection here uses only the
baseline driver, so its reset bounds cannot replace the combined
test with the additional mux driver.

With the same 30,392 marked arcs on `aperture-01`, the slow/6%
minimum gain is 91.51041920 ps. The bypass bound is 189.39274440 ps.
The tightest early loss allowance is 522.64917120 ps for the
non-slow group at 5%. With the proposed 200 ps and 120 ps bounds
the model has +0.21235530 ps above the hold target at 5% and
+28.48958080 ps setup at 6%. The same conditions that reject
the earlier layout now admit a physical trial. This uses only the
unchanged parent launch projection from `pads-jitter-01`. The graph
and all cell, clock and wire delays come from `aperture-01`.

### Checking what the resize actually changed

Use [paired graphs](../../scripts/timing_spillover.py) to check the
timing assumption itself. For one hold or setup path define its
residual as new slack minus the prediction for **that path**. The
prediction leaves bypasses alone, removes 200 ps early and adds
120 ps setup at slow on the two selected branches. There is no
assumed setup gain at fast or typical. Match clock and data vertices
by pin and transition, require the same edges and multiplicities,
and compare like launch and capture checks. Between a pair of
adjacent transitions use the minimum early and maximum late over
parallel edges separately. This compares paths through pin transitions.
It does not establish the timing of an individual conditional Liberty
arc within a parallel group.

For each data edge subtract the old early and late delays from the
new ones. Add the assumed early loss and late gain on the selected
edges only. A change can be negative, and the early change can exceed
the late one. Before native propagation add a potential difference
to the late column only. Choose zero at starts and
`v ≥ u + early − late` for every edge from potential u to v. Raise
all sinks to the largest sink potential and subtract that amount
from the late delay after propagation. The
[Lean proof](../../Pinwheel/Timing/Spillover.lean) shows why this
telescopes on every complete path. Enclose each clock edge's two
changes by their minimum and maximum. The common clock cancels.
Only the suffixes may widen this bound. Include the measured change
in each endpoint's hold and setup check, subtract the stock budget
constants and compare at the same external settings.

In each of the 252 rows and each mode the signed graph gives a
**lower** bound on the worst residual. The new class minimum minus
the predicted class minimum gives an **upper** bound on the same
quantity. A nonnegative lower bound supports the hypothesis on
every represented path in that row. A negative upper bound refutes
it even if the critical path changed. A negative lower bound alone
is inconclusive. These are tests of a placement estimate. A path can
miss that estimate and still have ample slack after routing.

As a control, pair slow/MAX at 5% on `aperture-01` with itself.
With no claimed change, all 14 classes give zero in both modes.
Asking for 120 ps at the selected buffers with the layout unchanged
gives −120 ps on both sides of the reset-to-register setup bound.
The late potential exactly removes 80 ps at each endpoint in this
control. The method detects the claimed gain was absent.

### Two buffers on the physical chip

In `drive-01`, change `fanout1114` and `fanout27` from
`sg13cmos5l_buf_1` to `sg13cmos5l_buf_2`. Keep every terminal
and consume exactly one 480 nm filler site to the left of each
original cell. Independent DEF and Verilog checks recovered both
swaps and all earlier edits. The router took 739 s. Ten of the
46,409 route records changed relative to `aperture-01`, including
`clknet_leaf_75_clk`. No terminals changed, and no routing marker or
antenna violation remained. The 263 changed clock routes in the
full readback are relative to the **frozen** design. Both supplies
were connected and all 11 supplementary enclosure checks passed.

All 6,039 register boundaries and 24 outputs passed the logic checks,
including initialization and rejection controls. Both demonstration
traces were unchanged from the previous derivative. The 18 original
timing cases and the 18 early-input cases passed without electrical
violations. With the frozen constraints the minima are +88.658 ps
hold and +966.379 ps setup. The stock constraints give +25.212 ps
and +312.420 ps. As before, these measurements supersede delay
estimates. The old one-stage price assumptions miss at 581 edited
pins when compared with this layout.

Six final output interconnect transitions reverse by at most 2 as
in the raw SDF. All meet the existing two tolerance tests. Across
nine primary graphs the native and exhaustive traversals agreed.
The largest differences from OpenSTA are 2.22815 fs hold and
12.20865 fs setup. Three setup comparisons exceed 10 fs on the
stock profile. No sign changes occurred. The controlling hold path
is still the self-loop at `engine.core._0653_`. The controlling
setup path is reset to `engine.core._2918_/D`.

| Macro derate | Aperture hold | Drive hold | Aperture setup | Drive setup |
| --- | ---: | ---: | ---: | ---: |
| 5% | 25.212355 | 25.212355 | 82.540797 | 312.417933 |
| 6% | 16.269174 | 16.283184 | −91.510419 | 140.556158 |

These are graph minima in ps for the intact networks and the
launch limits of the cut experiment. The resize recovered 229.877 ps
of setup at 5% and 232.067 ps at 6%. Under the edge profile the
kernel-checked clock limits are U + G ≤ 275.21235530 ps and
P − U − G ≥ 19,437.58206720 ps. The propagation sweep predicts the
first setup crossing around 6.754% at `engine.frontend._1131_/D`
and the first hold crossing around 7.549% on CRC. Eight endpoints
already miss setup at 7%. This concerns fixed arc values and the
original driver and load.

Did the estimate cover the path changes? Matching the two layouts
found 315,488 distinct data transitions per graph. At **each** of
5% and 6%, 27 hold classes supported the proposed changes on every
path, 11 refuted them and 88 were undecided. For setup, 63 classes
refuted them and 63 were undecided. These are the 14 classes at nine
corners per mode. In the worst 5% example the internal-to-port setup
minimum at slow/MIN was 2.701 ps below the prediction. It still had
8,795 ps of setup. Even the controlling reset class gained more than
predicted without establishing a 120 ps gain on *every* selected path.
The estimate justified running the experiment. The actual pass rests
on the new measurements. Zero adverse change elsewhere is unsound
even for this small two-buffer edit.

### How sensitive is the result to local wire changes?

[Mixing delays](../../scripts/timing_mixed.py) holds PVT fixed and
lets **each transition** use its own wire model. Use the smallest
early and largest late delay, and the largest check on each pin
and polarity, across MIN, TYP and MAX. Reconcile graph topology,
vertex names and launches before combining. Cancel the shared
clock prefix as before. This admits combinations that may never
occur together on a wafer. A miss here identifies sensitivity. It
does not show that any complete extracted network fails.

Use the primary extraction, the baseline driver and 6 fF output
loads, a zero output minimum and the earlier of zero and the
5% parent prediction less 100 ps. Require the late side to fit
4 ns. Use 20 ns period and 250 ps uncertainty. Check the partitioned
native traversal against the overall result on all 6,051 endpoints.
Require each class bound to enclose all three separate models. At
each rate, use the kernel to check the clock region for the 42
class and PVT pairs. The negative control tightens the uncertainty
limit by one graph unit (0.01 as). As elsewhere, this proof starts
at the supplied class table.

On `aperture-01`, all three complete networks at each PVT pass
at 5%. The independent choices at 5% give −29.45828485 ps hold
and −97.94787285 ps setup. The limits are U ≤ 220.54171515 ps
and P − U ≥ 19,847.94787285 ps without extra guard. All 39
hold failures are between different registers. The tightest is
`engine.frontend._1435_/Q` to `engine.frontend._1439_/D`.
Five endpoints miss setup, led by reset to `engine.core._2918_/D`.
At 6%, the bounds are −40.33893762 ps and −270.09920782 ps,
with 71 hold and 39 setup misses. These results motivate checking
the effect of the resize on both classes of failure.

On `drive-01` the same challenge gives −29.41124625 ps hold and
+131.92591090 ps setup at 5%. The resize removes all five setup
failures. Forty endpoints now miss hold, still all between different
registers. At 6% the minima are −40.29236990 ps and −38.03594792 ps.
There are 71 hold failures and two setup failures. Both rates retain
the same two controlling paths as before. This is a data-path
repair opportunity on a design that already passes the intact models.

### One choice for three different reserves

[Mixed.lean](../../Pinwheel/Timing/Mixed.lean) proves that walks
choosing a different model at every arc transfer to the enclosing
graph. It also shows how the endpoint check bounds and cancellation
of the shared clock apply, and why subtracting each test's own
reserve before intersection preserves the exact acceptance condition.
Fidelity of the fixed arc values and physical feasibility of a
combination remain external.

The [endpoint screen](../../scripts/timing_shield.py) tests the
complete networks with the same parent and pin constraints as the
mixed calculation. At each pin subtract the requested reserve from
both hold and setup in that case. Use 25 ps on the nine intact 5%
graphs, zero on the nine intact 6% graphs and 1 ps on the three
mixed 5% graphs. The last is a placement target in the additional
stress model. The mixed 6% stress remains a separate measurement.
Round down to integer fs, including for negative values. The native
Lean window is the intersection of those 21 shifted windows at zero
extra reserve. Require a choice for every one of the 6,051 endpoints,
including unedited outputs. Check every native decision independently.

In the first screen allow a buffer at an assumed net 27 ps minimum
gain with 1,300 ps setup cost. Try costs of 800, 500 or 300 ps only
with sites within 30, 16 or 8 µm respectively. Reserve the tightest
sites first. A D1 can claim 80 ps with a cost of 1,500 ps. Recover the
distance from final DEF locations, master widths, orientations and
the mirrored D pin rectangle in the pinned LEF. These distances
matched all 5,355 previously inserted D stages on `drive-01`.
Only allow a private branch with a single D load, excluding diode
branches. A second CRC stage must extend the exact observed path.
Both polarities on both shift paths have to show all expected
instances and cell types in electrical order.

The rejection control `leaves-aperture-01` reproduced the 39
different-register hold failures and five setup failures, then
rejected **12** pins after all three tests. Ten had negative setup
room. At `engine.frontend._1104_/D` and `_1105_/D` the needed
gains were 7.936 and 13.631 ps, with 254.887 and 255.618 ps to
spend, less than even the shortest buffer estimate. The negative
run retains the full native screen and stopped before creating a
route request. No one of the prices above resolves this result.

The additional `--bus` experiment repeats the ordinary screen and
permits a separate price only on the `engine.frontend._2028_.Y`
bank. Require the measured netlist to identify the NOR gate and
its bit on the bus. Allow 240 ps within 8 µm on a direct branch,
or 700 ps within 30 µm on a direct or once-buffered branch.
These remain hypotheses. In `compact-01`, bits 54 and 56 of that
bank gained 34.261 and 37.389 ps of hold and cost 205.924 and
213.207 ps of setup. Both neighboring D pins for bits 58 and 59
share the same gate type and the same A net as bit 56. Applying
the 240 ps assumption generally would be a mistake. Of the 599
NOR-driven buffers within 8 µm in that trial, 511 exceeded 240 ps
in at least one complete case. Every prospective result must go
back through detailed routing and endpoint measurement.

Check the exact achievable extra reserve in the resulting integer
windows. The [capacity proof](../../Pinwheel/Timing/Reserve.lean)
allows the entire menu at each register even if the physical sites
or matched drivers are unavailable. A negative bound rules out that
menu. A positive bound still needs a legal placement. `--analyze`
replays both timing and arithmetic without admitting any route.

The intact 6% constraint on `drive-01` leaves only 253.330 and
254.061 ps at the two short bank repairs. The standard estimates
reject both pins. With the matched prices, the native solver chooses
36 ordinary buffers, four distance-limited buffers and two D1s,
leaving 6,009 endpoints alone. The two D1s go to
`engine.frontend._1313_/D` and `engine.frontend._1439_/D`.
Among the 21 observations at each register, the maximum **additional**
common reserve under the menu is just 0.731 ps, at
`engine.frontend._1102_/D`. An arbitrary ideal integer delay
would allow 81.793 ps, limited by `engine.core._2918_/D`.
These numbers are in addition to the three different base targets.
The observed output ceiling is 166.156 ps extra. No physical gain
or legal site follows from those bounds alone.

The 0.731 ps optimum allows the choice to change. **Holding the
actual 42 choices fixed leaves only 0.212 ps** on the original
price assumptions, at the untouched `engine.core._0653_/D`.
Among the edited registers, `engine.frontend._0822_/D` would
have just 0.464 ps extra with its ordinary buffer. At 0.731 ps
the first-fit solver would instead choose D1 there and add
eight buffers to other registers. A separate regression checks
both the fixed limit and these nine differences.

### Can moving the clock tree suffice?

Consider any two shared leaves A and B of the routed clock tree.
A common phase change on B relative to A subtracts from A → B
hold slack and adds exactly as much on B → A, with all other
delays fixed. The [pair theorem](../../Pinwheel/Timing/Phase.lean)
gives the exact feasibility condition for a common hold target
`g` on just those two paths. With signed data gains `x` and `y`,
their initial sum plus `x + y` must be at least `2g`. This is
necessary even with other constraints and arbitrary leaf phases.

On `drive-01`, match all 6,039 clock terminals between the DEF
and netlist. Among 52 opposing leaf pairs in the internal hold
witnesses for the fast 5% mixed model, one has negative total.
The [path replay](../../scripts/timing_phase.py) computes the
shortest data delay from each specific Q, cancels identical
clock edges, then checks the rising D arrivals against the
native minimum at each endpoint. Compare the same start and
end pins on each intact network. Both names below are in
`engine.frontend`. All entries are ps.

| Fast 5% | 112 → 114, `_1435_/Q` to `_1439_/D` | 114 → 112, `_1247_/Q` to `_0493_/D` | Best common hold from phase alone |
| --- | ---: | ---: | ---: |
| MIN | 36.756145 | 76.193657 | 56.474901 |
| TYP | 34.573207 | 82.232265 | 58.402736 |
| MAX | 29.102968 | 86.636940 | 57.869954 |
| Independent arcs | −29.411246 | 18.733559 | −5.338844 |

For this mixed sensitivity test alone, the pair requires at least
10.67768740 ps combined gain for nonnegative hold and 60.67768740 ps
for a 25 ps reserve. This rules out pure phase shifts of those
whole leaves in the fixed model. Splitting a leaf, changing slews
or changing data paths alters the assumptions. The CRC data
destination `_1439_/D` was selected for one of the two D1 cells.
A positive sum alone would give no guarantee for other paths.

### Finding space for the four matched buffers

`shield-01` rejected the proposal before routing. Keeping every
power stripe clear, the greedy four-site filler search would put
each of the matched buffers 70–113 µm away, beyond both price
radii. Near `_1104_`, for example, the apparent spare sites at
x ≈ 613 µm sit on a Metal2 power stripe. Use the original frozen
DEF and the resized DEF to check four small exchanges. The
[bank placement](../../scripts/timing_relocate.py) reuses only
single-load constant-high reset footprints. It gives the
corresponding RESET_B pin to an existing high driver no further
than 35 µm away, under the same seven-load limit as the first
compact placement. No previous sharing assignment changes.

| D pin | Price radius (µm) | New center to D (µm) | Former occupant |
| --- | ---: | ---: | --- |
| `_1086_` | 30 | 8.057 | Private tie on net10580 |
| `_1100_` | 30 | 8.037 | Private tie on net10626 |
| `_1104_` | 8 | 3.237 | fanout3544 |
| `_1105_` | 8 | 6.163 | Shared tie on net8459 |

Move fanout3544 by 11.340 µm into the footprint of the shared
tie on net8102. That tie moves 56.280 µm to the private site
on net6385. The tie on net8459 moves 31.680 µm to the private
site on net6312. Recheck the 165 µm radius on every load of the
two relocated trees. The four original single-load trees are
eliminated. The readback compares the live netlist to the original
design, including reset polarities, sources and loads. Reconstruct
the area of all moves from LEF and both DEF files and check each
requested center-to-D distance independently. A fit in this model
still needs legal routing, new extraction and timing.

### Could a single estimate explain a family of repairs?

For each matched endpoint and condition, let `h,s` be the prior
hold and setup after subtracting the required reserves, and
`x,y` the new pair. Keep that condition fixed when computing
the net changes. The critical paths are free to change. For an
additional reserve `g`, a common lower bound on hold gain `a` and
upper bound on setup cost `b` must meet both requirements.

```text
g ≤ h + a ≤ x
g ≤ s − b ≤ y
```

The [calibration proof](../../Pinwheel/Timing/Calibration.lean)
shows exactly when such an effect exists. The largest `g` is

```text
min (min(x − h) − max(−h), min(s) − max(s − y)).
```

The four extrema may be on different pins at different corners.
All of the new margins could meet their targets even if this
bound is negative. In that case one pair of estimates cannot
both explain the observations and justify every original edit
in the group. This is a limitation of prediction at that
granularity. It is distinct from a physical timing failure.
The [adapter](../../scripts/timing_calibration.py) checks the
original first-fit choices and both sets of per-pin joint minima.
It replays the 21 pairs per edited register with the kernel, and
tests that a one-fs overstatement of the gain is rejected. These
statements concern the whole-fs screen scores, each floored
before subtraction. A change between two unrounded scores can
differ from the reported change by less than 1 fs.

#### Measured effects after protection

On `shield-03` all 42 chosen prices covered the 21 observed
changes at their own pins, including the cost of the antenna
repair. The table uses ps. The last column is the extra
reserve one common estimate could justify across the edits
in that group at these observations.

| Group | Pins | Need | Least gain | Most cost | Room | Extra |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Ordinary buffer | 36 | 26.536 | 47.532 | 1,017.260 | 1,425.723 | 20.996 |
| 30 µm NOR bank | 2 | 9.138 | 37.347 | 150.283 | 763.693 | 28.209 |
| 8 µm NOR bank | 2 | 13.632 | 37.848 | 145.377 | 253.330 | 24.216 |
| D1 | 2 | 30.412 | 161.520 | 612.563 | 11,055.720 | 131.108 |

The mixed 5% result improved from −29.411246 to **+1.017936 ps**
hold, with +128.862255 ps setup. No endpoint missed timing.
All 6,051 now meet the three joint targets. The original two
opposing paths on leaves 112 and 114 now have hold of +133.989
and +18.884 ps. The primary mixed pass at 6% still finds
29 hold and two setup failures, led by reset with −12.009330
and −41.127431 ps.

The smallest **whole-design** excess at the joint targets is
just **17 fs**, on the untouched bit 56 at `_1102_`. Of 6,009
untargeted pins, 6,002 changed at least one reduced score.
Repricing only the edited paths would miss that limit. In
contrast, the complete primary edge profile without mixing
passes hold through the end of the 8% sweep. Its first setup
crossing is at (6 + 2,159,070,106 / 4,010,451,229)% on
`_1104_` under the fixed-arc model. These are distinct tests.

### Include the second resistance extraction

The alternate 5% intact replay on `drive-01`, including the
earlier input profiles, matched the direct signs at every
endpoint in 27 cases. No hold difference exceeded 10 fs. Six
setup differences exceeded 10 fs. The largest differences
were 2.22815 fs for hold and 13.07350 fs for setup.

The independently mixed stress is sensitive even to this second
set of resistance numbers. Use both extractions, including the
unchanged MAX control, and widen the two directional terminal
wires before combining them. Compare the same resized chip and
the same pad assumptions. Units in the table are ps. Counts
refer to distinct failing endpoints across all three PVTs.

| 5% model | Hold | Setup | Hold failures |
| --- | ---: | ---: | ---: |
| Complete alternate networks, graph | +25.202 | +312.417 | 0 |
| Mixed primary | −29.411246 | +131.925 | 40 |
| Mixed both | −36.044403 | +118.717782 | 60 |

Adding the alternate choices to the mixed model reduced some
hold margins by up to 25.204 ps and some setup margins by up to
14.301 ps. At 6% the combined stress produces −46.887933 ps
hold and −51.105044 ps setup, with 144 and two failing endpoints
respectively. The complete alternate graphs at 6% have minima of
+16.899 and +140.556 ps. This comparison is specific to how
the same physical traces are enclosed. It supplies no probability
of either stress case.

On the 42-edit chip, enlarging the mixed model brings back
18 hold failures. All three complete alternate networks still
pass at every PVT. Applying the same graph and endpoint checks
to both sets of wires gives the following comparison in ps.

| `shield-03` | Hold | Setup | Missed hold | Missed setup |
| --- | ---: | ---: | ---: | ---: |
| Intact alternate, 5% | +25.202 | +308.476 | 0 | 0 |
| Mixed primary, 5% | +1.017936 | +128.862255 | 0 | 0 |
| Mixed both, 5% | −10.656312 | +115.653149 | 18 | 0 |
| Intact alternate, 6% | +20.280 | +107.953 | 0 | 0 |
| Mixed primary, 6% | −12.009330 | −41.127431 | 29 | 2 |
| Mixed both, 6% | −31.840454 | −54.197493 | 102 | 3 |

The two controlling paths for both enlarged rates start on reset
and end at `engine.core._0979_/D` for hold and
`engine.core._2918_/D` for setup. These are different registers.

### Pricing the wider set of wire choices

Retain the 25 ps and 0 ps targets at 5% and 6% on each complete
extraction, including the alternate resistance. Replace the three
mixed 5% cases by their wider envelopes with the same 1 ps target.
This yields 39 rows per endpoint. The MAX repetition is intentional.
Rebuild both envelopes from the saved transitions and all the
complete networks before admitting a placement.

The short second buffer at bit 54 of the NOR bank on `shield-02`
cost at most 152.312 ps across the 18 original timer cases. Test a
180 ps cost with 27 ps gain **only** for a second buffer at bit 56.
Require `engine.frontend._1102_/D`, the matching NOR source,
the existing `pw_delay_4991` branch and both buffer distances
within 8 µm. The observed cost at bit 54 motivates the experiment
but does not bound bit 56. Replay the original bus prices as
a separate control before accepting this alternative.

The fifth site at (586.080, 223.020) µm gives 4.383 µm from
the buffer center to D. Move the high driver on net9102 to
the site on net10632. Give the reset on `_1109_` to net5618
and use net10259 for `_1103_` instead of net9102. Before
routing, replaying the five proposed swaps against the two DEF
files preserves the seven-load cap on every shared reset.

The native screen on `drive-01` left 5,986 endpoints unchanged.
It selected 55 ordinary buffers, four D1s, one nearby buffer,
the four original matched sites and the extra bit-56 buffer.
The prior menu rejected bit 56. It needed 2.602 ps of gain with
187.830 ps to spend. With the new price the fixed 65 choices
have just 0.156 ps extra at untouched `_0919_`. Among the
proposed edits, `_1432_` has 2.527 ps extra. Reoptimizing with
every price available everywhere would give 7.830 ps, requiring
612 changes to the choices. The ideal integer-delay ceiling is
75.168 ps and the unchanged output limit is 166.050 ps.

The plan was selected before the enlarged result on `shield-03`.
Relative to that earlier plan it picks D1 instead of a buffer at
`_0397_` and `_0822_` and adds 23 targets. Those 23 are **exactly**
the endpoints that were below 1 ps in the enlarged 5% result
on `shield-03`, including the 18 negative ones. None was among
the original 42. This checks where to intervene on a different
routing result. The new circuit still has to survive re-extraction.

If we instead add a stage to the already routed `shield-03`,
the remeasured 6% setup budget at bit 56 has fallen to 158.147 ps.
The 3.324 ps needed there cannot be bought with any option
in the expanded menu. The exact extra reserve is −3.324 ps
even with all prices available at every pin. Returning to
`drive-01` for the 65 edits therefore matters. The portable
screen compares the two 39-condition reductions against all
6,051 earlier 21-condition reductions, the intact class tables,
the alternate intact extrema and the enclosing mixed class
limits. The compact tables keep the per-pin minima. The
full observations and extraction correspondence are local.

### Protected result of the 65 edits

`widen-02` passed equivalence, initialization and the public
trace on the final 100,667 instances. `select-widen-02` also
reproduced the separately prepared select lead of 2,282 cycles.
Both rails connect and all eleven supplementary enclosure checks
pass. Its initial nine-case hold and setup minima were +88.658
and +961.380 ps. On the nine stock cases they were **+25.212
and +222.514 ps**, with no endpoint missing either target.

All 65 net effects on these 18 cases fit their assumed prices
relative to `drive-01`. This claim is specific to the latest
pass. Across the earlier stages the review still found 584
misses of other estimates. Hold and setup minima in the last
two columns concern only the edited pins of that kind, in ps.

| Added cells | Count | Least gain | Greatest cost | Least hold | Least setup |
| --- | ---: | ---: | ---: | ---: | ---: |
| Ordinary buffer | 55 | 33.831 | 945.157 | 71.179 | 668.251 |
| Nearby buffer | 1 | 41.393 | 124.091 | 71.427 | 1,031.845 |
| NOR bank, 30 µm | 2 | 37.686 | 175.103 | 68.434 | 807.598 |
| NOR bank, 8 µm | 2 | 38.537 | 172.585 | 65.657 | 279.622 |
| Bit 56 | 1 | 37.651 | 165.503 | 81.325 | 222.514 |
| D1 | 4 | 120.959 | 609.963 | 152.725 | 633.201 |

At zero input and output minima the checked clock limits are
U + G ≤ 275.21236765 ps and P − U − G ≥ 19,527.48726125 ps.
The hold limit is a self-feedback path on `engine.core._0653_`.
Setup goes from `engine.core._2199_/Q` to the second-stage
bit 56. The stock, early and edge comparisons had no sign
disagreements. The largest errors were 1.718 fs hold and
12.344 fs setup, rounded up. Across 15 queries against the
already built table the median latency was 4.642 ms.

| Local view | SHA-256 |
| --- | --- |
| Implemented Verilog | `49c2a2c18595a5932b875e9fb704675eef8e38b6b93138228742990de127e900` |
| Filled ODB | `55ec3187bfe57e60e5d0ec7e0f83ef4f18e2a070290c67349c4b9f62ea19bf3f` |
| Reference CDL | `974b7c7c754121df51bf6337840504491ff8b31a107b87939b75d78c414855e9` |
| Abstract LEF | `0a1d4097539a2644b615014613860037bb3ab33185afdadbf6b1a5699dca1d0f` |
| GDS as exported | `d1a97f816163a39674f35a487c28b8adc64c05ebee5f4784b05a0e708ed3dfc0` |
| GDS after timestamp normalization | `54c0e7065d874896a7ee3e1d83236c82a172976593d59882efae83fb2d6123c1` |

### Does the physical result survive the wider timing tests?

The 275.21236765 ps hold ceiling for `widen-02` predicts that
275 ps of clock uncertainty works and 276 ps fails. Without
changing the 20 ns period the direct challenge in `limit-widen-02`
gave +0.212 ps and −0.788 ps at the two settings. All 6,051
endpoints passed at the former. At the latter, 12 of the 13
hold misses were on feedback. Setup retained +197.513 and
+196.513 ps. Agreement was within 1 fs for hold and 3 fs for setup.

Increasing the macro derate from 5 to 6% still gives +20.054 ps
hold and +20.687 ps setup on the primary intact graphs. The
[derate proof](#varying-the-early-and-late-derates) predicts the
first setup crossing at (6 + 413748114/4036506661)% or about
6.10250%, again on bit 56. The nine intact graphs stay positive
for hold through 8%. This uses 54,459 endpoint and corner pairs
per mode. The archived projection with a 100 ps advance and
both zero macro minima gives the following stronger stress.

| Independent choices | Derate | Hold (ps) | Setup (ps) | Hold misses | Setup misses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Primary | 5% | +4.052169 | +119.063132 | 0 | 0 |
| Both extractions | 5% | +1.157230 | +113.242099 | 0 | 0 |
| Primary | 6% | −3.675545 | −81.681738 | 10 | 5 |
| Both extractions | 6% | −19.470610 | −87.441496 | 79 | 6 |

In the larger 5% test `engine.frontend._1287_/Q` to
`engine.frontend._0919_/D` leaves 157 whole fs beyond the
target. In the larger 6% test it is reset into
`engine.core._3938_/D` that limits hold. This is a stress
on the delays, not a measured failure of an intact network.
All 52 opposing phase comparisons in `phase-widen-02` are
nonnegative. The two 112/114 paths give a 74.100476 ps
upper bound on their common achievable slack by skew alone.

The 39-condition result now selects **keep on every endpoint**.
Allowing arbitrary reassignment of the catalogue at every D
pin gives a 14.134 ps extra-reserve bound at `_2937_`. At that
level 1,960 choices would need to change. The ideal-delay
limit is 20.687 ps at bit 56. Unchanged outputs allow 166.050 ps.

The separate paired test in `calibration-widen-04` includes all
2,535 observations on the 65 edits relative to `drive-01`. None
missed the assumed price. Ordinary buffers now have at least
33.454 ps measured gain and at most 953.415 ps cost. A shared
effect covering those samples can support at most 8.981 ps extra
on the edited group. Bit 56 gained at least 36.704 ps and cost
at most 167.143 ps. Changes in the reduced margins extended to
5,979 unedited endpoints. This limits any inference about
repeating the selection on a different route.

The empty `calibration-widen-02` attempt paired unequal numbers
of conditions and was rejected. The equal-size run ending in
`-03` exceeded the kernel's default recursion depth. The accepted
replay raises that limit for the 2,145-item ordinary buffer
group, requires the standard axiom list for every group and
still rejects the deliberately overstated effect.

### A chip-side test for reset skew within the projected row

Combine the wider mixed graph with the two borrowed profiles per
slot from the [row experiment](#how-much-does-slot-placement-change-the-timing-budget).
Keep the baseline 6 fF and driver. The 5% mixed graph alone had
+1.34263530 ps on reset into `engine.core._3938_/D`. Charging
3.100 ps more on this channel gives **−1.75736470 ps**.
Fourteen registers fall below 1 ps at a 100 ps advance.
Other data inputs retain at least 106.166 ps. These are extrema
over independently selected delays and borrowed arrivals.
The direct timing runs measure intact networks separately.

Try one more physical repair at zero offset. Use the same 39
timing conditions, with the mixed conditions now including the
earliest edge from the projected row and 102 ps advance. The
extra 2 ps tests sensitivity to small changes after routing.
For each input class first undo the exact earlier-of-zero-or-
vacant charge. Reapply the earlier of zero and the new minimum
before reducing over launches. Require that every endpoint
retains its prior setup value, its hold cannot improve, the
latest arrival stays within 4 ns, and the class and per-pin
minima agree. Use this rule for choosing edits only on the
expanded mixed test. The intact targets stay at 25 ps for
5% derating and zero for 6%.

The additional tight branch ends at bit 7 of word 10 in the
core. Its register `_2914_` has only 243.028 ps setup to spend.
Test the 27 ps gain and 240 ps cost hypothesis only with the
measured NOR `_5822_._136_`, existing buffer `pw_delay_2426`
within 11 µm, and a second buffer within 8 µm. Its original
high reset driver on net7470 occupies a suitable site 5.342 µm
from D. Assign that reset to the adjacent tie on net7492,
which has just one receiver. Independent replay against the
frozen DEF counts 3,619 removed private ties, 915 donors and at
most seven receivers per donor across the proposed exchanges.
The constant reset pin is distinct from the synchronous reset
signal on the timed D path. The placement still needs physical
readback, extraction and connectivity checks.

The `row-drive-01` screen changes the reduced window at 251 pins.
Of these, 20 need a change of cell. It preserves the 65 earlier
choices and adds 19 ordinary buffers and the constrained buffer
at `_2914_`. That endpoint needs at least 3.110 ps and has only
3.028 ps extra setup room under the proposed price. The existing
choice at `_0919_` still has just 156 fs of modeled extra room.
The pre-route control without the bit-56 price fails at the same
pin as before. All six proposed site distances were checked on
`drive-01` before this run.

As a separate control, `row-widen-02` rechecks the proposed
102 ps advance on the already repaired circuit. Eighteen pins
are negative and 19 fall below 1 ps. **All 19** are among the
20 additions. The spare is `engine.core._2575_/D`. A direct
follow-on pass here would leave only 237.960 ps of setup room
on `_2914_`, insufficient for the core buffer. The abstract
menu offers the 180 ps bit-56 price. The placement check rejects
using that estimate here. This is another reason to start from
`drive-01`.

### Intersect the mixed graph and the host interval

The [joint projection](../../scripts/timing_region.py) takes
the 42 class pairs across three cell corners in graph units
(0.01 attoseconds). Remove the earlier input charge, 250 ps clock
charge and 20 ns period from the class values. Keep separate
register and output checks on reset. Pass 30 input holds in 27
groups to the launch proof alongside the zero-minimum macro table.
The nominal launch must work for every matching pair of input
hold and borrowed arrival, including skew of either sign. This
adds 720 or 3,120 pairings and retains every macro check at zero
minimum input and output delay.

The generated theorem `projected` intersects the launch condition
with the macro timing region for every integer period and offset
and natural clock uncertainty, guard and jitter. The kernel also
rejects adding a single graph unit to the clock limit or relaxing
the earliest host launch by one unit. Extraction, slew, class
membership and the signed arrival conversion remain external.
As a cross-check, the timing tests independently translate each
mixed class at the adjacent whole femtoseconds.

Under the 5% wider envelope at 20 ns, 250 ps uncertainty, 1 ps
reserve and ±100 ps launch error, `widen-02` permits **2.75736470
to 2,433.500 ps** within the borrowed row or **145.75736470 to
2,297.450 ps** across all rows. The whole-chip condition rules
out any offset at 6% because of the internal and setup misses.
The same condition also rules out `drive-01` and `shield-03`
at 5%. This is a stronger assumption about wire variation than
the direct timer uses. It only tests the baseline driver and 6 fF.

```sh
python3 -B scripts/timing_region.py --benchmark widen
python3 -B scripts/check-timing.py --quick --offset-ps 250 --mixed-guard-ps 1
```

The quick command reports the intact and mixed targets separately.
To run the extra placement screen locally, use the existing
two-extraction `timing_shield.py` procedure with `--row` and a
fresh tag. Reopen its parent with `--row` for calibration.
Comparing different launch profiles is rejected.

### Direct launch and load tests on the widened design

`output-widen-02` measured +408.228 ps output hold with no
minimum output delay and +291.157 or +294.408 ps with the
two driver models and the projected arrivals. In `load-widen-02`
and `early-widen-02` the chip passed all 72 aligned and all
72 advanced loaded cases. Worst hold was +25.203 ps and worst
setup +222.418 ps for both. Increasing the load changed no
register measurement. The output minima changed from +288.092
to +188.092 ps hold, with +5,050.016 ps setup either way.
The 100 ps advance prediction missed by at most 1 fs. Pulse
slack was at least 9.645217 ns and electrical violations were
zero. The SPI select caveat persists. Same-edge ordering can
miss by 3,354.006 ps. Retain the separately tested select lead.

### Placement and extraction of the 85 edits

The two passes under `4ce0e371` started from `drive-01`.
`skew-01` finished in 762 s with zero routing markers. It had
one antenna violation. The Metal3 cumulative ratio at
`engine.frontend._1424_/D` was 223.94 versus 200 on
`pw_delayed_5419`. Retain its `route/after.rpt` as a failed
control. `skew-02` added `pw_ant_3` on that branch 12.782 µm
from D. The 707 s reroute completed with zero routing markers
and zero antenna findings.

The filled result contains 100,730 instances and 46,488 nets.
Readback identified 266 clock routes with changes relative to
the frozen layout. The timing results below use fresh extraction.
The buffer at `_2914_` landed 5.342 µm from D and the new reset
connection measured 6.076 µm. The maximum shared reset load was
0.09033 pF with up to seven receivers per donor. Of the original
240,957 decap sites, 9,016 were used for other functions
(1,060 × 7 and 399 × 4), **3.74% of their footprint**.
The width of `decap_8` is 3.36 µm in the supplied LEF. Each
site is 0.48 µm. The footprint change does not determine the
change in stored charge or local voltage.

`skew-logic-02` checked the 6,039 register functions and
24 outputs, initialization, two reset mutants and all four
mismatch controls. It reproduced the original public trace.
`select-skew-02` passed with the 2,282-cycle select lead.
`enclosure-skew-02` passed all 11 supplementary checks.

On the 18 original timing cases the repaired design gave
+88.658 ps hold and +963.306 ps setup under the initial model.
With stock constraints the minima were **+25.212 ps** at
the feedback into `engine.core._0653_` and **+221.590 ps**
at `engine.frontend._1102_/D`. All paths passed. The smallest
pulse slack was 9.685032 ns. Worst fanout was eight, at its
limit. Maximum capacitance retained 3.384 fF at `fanout612/X`
and maximum slew had 483.547 ps left.

All 85 new edits fit their assumed net prices on these cases.
The 74 ordinary buffers gave at least 33.831 ps of hold with at
most 946.082 ps of setup cost. The core bit-7 stage gave at
least **37.295 ps** of hold for at most **106.221 ps** of setup
cost, leaving +67.289 ps hold and +327.754 ps setup there.
The bit-56 stage cost up to 166.427 ps. The earlier repair
estimates still have 582 misses. Use direct measurements for
the actual layout.

| Local view for `skew-02` | SHA-256 |
| --- | --- |
| Implemented Verilog | `96f99ae19710a8ccc404d6f1614ac47551cdd3b89231db0e3ac3b89a9e337680` |
| Filled ODB | `3e8ce8bf8128e18c86efc10350ddddad80fb7b4636acb3f4e2c27f2c371f486f` |
| Reference CDL | `03bc58f3a2ef94a8ffd426a0f3fa9dbb33bb4b70ab05d3c1a31cf4c906c80311` |
| Abstract LEF | `341924a41118da6b1cc25e6ce2c2cdf76dccaac147b7e4f5452e2ea197f813f2` |
| GDS as exported | `0b71b3955a6d8c2ad153f4ef4c6cd06fb67f2137d6938e7f8e0a0d60c9132c85` |
| GDS after timestamp normalization | `e46eb7f94f40dba661f425d9d3c4d769657c5e4a71c576c7c5ec85a4969d1702` |

### Native replay on the 85-edit chip

Both supply nets connect to the expected 201,460 supply terminals
in `grid-skew-02`. The alternate resistance replay in
`itf-skew-02` gives a worst stock hold of +25.203 ps with
+221.590 ps setup. The audited transition export, exhaustive
replay and partition checks in `arcs-skew-02`, `cert-skew-02`
and `budget-skew-02` include every timed endpoint in the nine
primary networks. The other resistance has its own transition
and graph check. Across the 27 primary stock, early and edge
comparisons the largest errors, rounded up, were 1.718 fs hold
and 12.226 fs setup. Twelve setup comparisons exceeded 10 fs.
No sign changed. A native query took 4.75–6.18 ms in these
three samples on the previously compiled class table.

The exact primary macro inequalities in `proof-skew-02` are

```text
U + G ≤ 275.21236765 ps
P − U − G ≥ 19,528.41132855 ps
```

The direct 275 and 276 ps uncertainty challenges in
`limit-skew-02` gave +0.212 and −0.788 ps hold. Thirteen
endpoints failed at the higher value, including eleven feedback
paths. The same hold ceiling holds for both protected attempts.
For the five-cycle return experiment with a 25 ps guard, allow
at most 31,961.13814720 ps from clock output to raw input and
require stability through 59,365.06613205 ps from launch.

On the intact graphs at 6%, `derate-skew-02` yields +20.056214
and +19.754190 ps. At 7%, hold retains +14.591051 ps while setup
loses 182.080292 ps. At 8%, the respective results are +9.125889
and −383.914773 ps. `rate-skew-02` proves the first setup crossing
at (6 + 1975418994/20183448151)% or about **6.09787%**. Hold
remains nonnegative through 8% in this experiment.

### The reset result after routing

On the same 5% mixed test and 100 ps advance within the
projected row, the worst reset margin improved from −1.757365
to **+4.686060 ps**. The limiting reset endpoint moved from
`_3938_` to `_2587_`. At the 102 ps design advance it still
has +2.686060 ps. The internal path from
`engine.frontend._1287_/Q` to `engine.frontend._0919_/D`
is now the chip limit at **+1.157187 ps** for both advances.

| Independent arc choices on `skew-02` before borrowing other slots | Derate | Hold (ps) | Setup (ps) | Hold misses | Setup misses |
| --- | ---: | ---: | ---: | ---: | ---: |
| Primary | 5% | +4.049736 | +118.138667 | 0 | 0 |
| Both extractions | 5% | +1.157187 | +112.316884 | 0 | 0 |
| Primary | 6% | −3.678000 | −82.615346 | 11 | 6 |
| Both extractions | 6% | −13.741612 | −88.375848 | 54 | 7 |

On the 52 paired leaf paths in `phase-skew-02` there are no
negative sums. The 112/114 pair has +129.981362 and +19.220567 ps
of hold in the primary envelope. Their mean bounds the common
reserve available on the pair by clock offsets to 74.600964 ps.

With a 1 ps guard, ±100 ps launch interval and 250 ps clock
uncertainty, the kernel accepts the nominal range
**−3.68606035 to +2,433.500 ps** on the same row. Across
the entire control it accepts **+139.31393965 to +2,297.450 ps**.
An aligned launch then misses by 138.313940 ps on reset and
by 14.646481 and 6.988053 ps on bits 2 and 7 before guard.
Across all profiles a nominal +250 ps is inside both 5% windows.
No nominal offset can fix the stronger mixed 6% internal failures.
These bounds retain the 4 ns setup maximum. A positive offset
requires a real guarantee from the system driving the pins.

### How much of the new margin came from the edits?

`row-skew-02` charges 25 ps to intact 5%, zero to intact 6% and 1 ps
to the mixed 5% result. The latter includes the earlier of zero
and the projected row at −102 ps. All 6,039 D pins and 12 outputs
clear the three reserves at once. The least extra room after
rounding down is **157 fs** on `engine.frontend._0919_/D`.
`wide-skew-02` and `row-skew-02` both admit an extra 14,134 fs
with the menu relaxed to every register, 19,754 fs with an ideal
one-for-one delay and 166,050 fs on the fixed outputs. These
are capacity bounds for independent edits. The existing chip
has much less room.

`calibration-skew-02` compares the same 39 observations on
`drive-01` and `skew-02` at each of the 85 requested destinations.
All 3,315 comparisons meet the hypothesized gain and cost limits.
The smallest common surplus for a cell family was 8,981 fs across
the 74 ordinary buffers. The tightest surplus with one price per
pin was 16,669 fs on `engine.core._0979_/D`. The reroute changed
at least one reduced bound at 5,959 *other* endpoints. All but
seven endpoints changed somewhere in the joint table. This is
why the full replay matters even with accurate local estimates.
The smallest ratio of worst cost to least gain on an edited
pin was 108,612 / 39,090 ≈ 2.78 at `engine.core._2317_/D`.

### Could we remove the remaining host requirement across rows?

[Offset.lean](../../Pinwheel/Timing/Offset.lean) asks this question
on `skew-02`. Keep all 39 checks, including the zero-minimum macro,
and require the mixed 5% input checks with *all* borrowed arrivals,
±100 ps launch error and 1 ps reserve. Keep the 4 ns setup maximum.
At a nonnegative nominal offset `d` no greater than 2,297.450 ps,
only the additional early input constraints move. Private changes
with nonnegative early gain cannot invalidate the earlier fixed
hold checks. Each must pay its late cost from the minimum setup
room across all 39 checks at that D pin.

[The replay](../../scripts/timing_offset.py) checks every input
class against the mixed proof, debits each target and rounds down
in fs. For a pin with projected hold `h`, available setup `s` and
a cost of **at least** `k` per fs of early improvement, the best
possible requirement in that model is `d ≥ −h − floor(s/k)`.
The catalogue version substitutes the largest affordable gain
from a single entry. The kernel proves both directions for all
integer offsets on the whole table, using the same partition into
dominated and limiting points as the reserve proof. It rejects a
1 fs overclaim on every bound. The native screen also checks the
last failing and first passing catalogue offsets.

| Hypothesis for independent changes | Least nominal offset (ps) |
| --- | ---: |
| No change | 139.314 |
| Full catalogue everywhere, including bank and leaf prices | 106.953 |
| Arbitrary whole fs with cost at least three times gain | 61.471 |
| At least twice | 38.730 |
| At least equal | −29.493 before intersecting with nonnegative offsets |

The unmodified limit is on `engine.core._2587_/D`. For every
other hypothesis the limit comes from `engine.core._2914_/D`,
where 106.953 ps of improvement must fit inside 136.446 ps of
setup. No nonzero entry fits that budget. At aligned launch
847 pins need help, 834 get a choice and 13 have none. Only
two still fail under the two-for-one floor. Even the permissive
catalogue needs 136 edits at +106.953 ps. A *shared* reset delay
at equal price has a separate limit of +24.796 ps on reset alone.
It must supply 139.314 ps while leaving 114.518 ps for setup.

The ratios test hypotheses suggested by the last route. They
are not physical laws. An upstream change specific to a branch,
logic restructuring or a better relative arrival can invalidate
the price assumptions. A real location and launch specification
are more useful here than hundreds of speculative edits.

```sh
python3 -B scripts/timing_offset.py --benchmark skew
python3 -B scripts/timing_offset.py --benchmark skew --screen-only --offset-fs 106953
python3 -B scripts/timing_offset.py --wide wide-skew-02 --tag offset-skew-02 \
  --trial "$trial" --recheck
```

### Testing the remaining setup edge and a stronger guard

The fixed 85-edit design survived 72 aligned and 72 earlier
loaded cases (advance 100 ps). Both had +25.203 ps hold
and +221.494 ps setup. On outputs alone the hold minima were
+288.092 and +188.092 ps. The largest error for the shift was
1 fs. The [independent rate test](../../scripts/timing_derate.py)
tested the primary extraction at zero input and output minima.
Each row includes nine corners with 6,051 measured endpoints each.

| Macro derate | Worst hold (ps) | Worst setup (ps) | Negative setup observations |
| --- | ---: | ---: | ---: |
| 6.09% | +19.564 | +1.597 | 0 |
| 6.10% | +19.510 | −0.419 | 1 |
| 8.00% | +9.126 | −383.922 | 29 |

`dcheck-skew-02` agrees with every sign predicted in
`derate-skew-02`. No endpoint landed more than 12.313 fs
outside its prediction. Setup at `engine.frontend._1102_/D`
crossed first. These coherent changes differ from the independent
wire choices in the mixed test.

The next question is how much of the residual uncertainty we
can absorb on the projected row. Return to `drive-01` and
raise all three reserves at once. Keep every observed number
and endpoint unchanged. Use `--extra-fs` in
[timing_shield.py](../../scripts/timing_shield.py) to charge
the same additional reserve for both hold and setup in the
native solver and independently in the reduced-table check.

| Extra reserve (ps) | Requested register delays |
| ---: | ---: |
| 0 | 85 |
| 1 | 102 |
| 2 | 128 |
| 2.5 | 152 |
| 3 | 175 |

At 3,029 fs the solver first substitutes the tandem price on
`engine.core._2914_/D`. Only the original bank has a placement
rule for that option. At 3,000 fs all special prices fit their
specified uses. Keep 84 earlier choices, use a longer delay
at `engine.frontend._1432_/D` and add 90 new buffers.
`guard-drive-01` has exactly the same reduced table as
`row-drive-01`. Before routing the weakest predicted extra
room is 3,008 fs at `engine.core._1909_/D`. The experiment aims
for 28 ps on intact 5%, 3 ps on intact 6% and 4 ps on mixed 5%.
Its first question is whether these gains survive physical changes.
The broader 6% mixed test remains independent.

### The failed 3 ps placement gives a tighter bound

`guard-01/route/container.log` records an early stop on
`engine.core._1787_/D`. The 175-edit plan required a buffer within
8 µm. OpenROAD offered 28.677 µm. Keep this attempt as a failed
control. There is no timing result for that placement.

The [site check](../../scripts/timing_sites.py) uses the same
`drive-01` DEF as the failed experiment. It decodes the D pin from
the fixed cell rectangle, row orientation and origin. Enumerate
all runs of four consecutive passive sites on a row in one
orientation. Exclude the same protected tails as the worker.
Include footprints the power stripes could block and allow all
pins to use the same space simultaneously. Even let all six
registers with reserved placements use any price independently.
Group the remaining pins by which radii could reach them.

`sites-drive-01` contains 52,979 passive cells and 219,172
potential buffer centers. The nearest candidate to `_1787_`
is **24.357 µm** away even with these relaxations. Its remaining
hold and setup room are 2.166 and 351.613 ps. The close buffers
cannot reach it. The other prices cost more setup than it has.

| Reachable price set in the relaxation | Endpoints | Maximum extra (ps) |
| --- | ---: | ---: |
| All prices | 2,438 | 7.830 |
| No 8 µm prices | 1,604 | 8.175 |
| No 8 or 16 µm prices | 1,997 | 2.166 |
| Fixed outputs | 12 | 166.050 |

Given the four price sets, the kernel checks the equivalence
between feasibility and **extra reserve ≤ 2,166 fs** across all
6,051 endpoints and rejects 2,167 fs. The geometry and grouping
are checked outside Lean. The upper bound applies to this
one-stage model on this floorplan. Another legal rearrangement
or an effect outside the quoted prices could exceed it.
Competition, access and rerouting can still defeat a plan below
the bound. A new `--shield` run checks the requested radii against
the actual DEF before starting the full replay or creating a
route directory.

```sh
python3 -B scripts/timing_sites.py --benchmark drive --extra-fs 3000 --fast
python3 -B scripts/timing_sites.py --benchmark drive --extra-fs 2166 --require-fit
python3 -B scripts/timing_sites.py --capture drive --row row-drive-01 \
  --review drive-review-01 --timing "$timing" --tag sites-drive-01 --recheck
```

### Route at the site-limited guard

`guard-drive-02` applied exactly the same 135 choices as the
site screen at 2,166 fs. All 50 additions to the earlier plan
were ordinary buffers. The two passes under `5b80b0e2` left the
135 changes in place (131 buffers and four delay cells).
`guard-02` took 835 s. It finished with zero route markers and
one Metal3 cumulative antenna ratio of 218.15 versus 200 on
`pw_delayed_5486`. Keep the failure in `route/after.rpt`.
`guard-03` placed `pw_ant_3` 9.657 µm from the D pin of
`engine.frontend._1571_` and finished in 750 s with zero markers
and no antenna violations. The final netlist has 100,853 instances
and 46,538 nets. Relative to the original, 267 clock routes
changed. 9,332 of 240,957 decap sites are now used for other
functions (1,100 × 7 and 408 × 4, **3.87%**). The follow-up
[DC analysis](streaming-8x4-guard-release-20261228.md#power-and-current)
replayed two workloads. Transient rail behavior remains unmeasured.

`guard-logic-03` passed all 6,039 register and 24 output comparisons,
initialization, reset controls and trace replay. `select-guard-03`
confirmed 2,282 cycles of lead. The 11 enclosure checks passed.

| Routed result | Hold (ps) | Setup (ps) |
| --- | ---: | ---: |
| Primary, original constraints | +90.726 | +936.399 |
| Primary, stock constraints | +27.178 | +209.649 |
| Alternate resistance, original | +90.714 | +936.399 |
| Alternate resistance, stock | +27.167 | +209.649 |
| Alternate resistance, zero input and output minima | +27.167 | +209.649 |

The active feedback on the stock chip was `engine.core._1787_`.
The worst setup endpoint was `engine.frontend._1102_/D`.
Minimum pulse slack on the 18 primary cases was 9.684472 ns.
Fanout reached its limit of eight. The tightest capacitance
margin was 3.874 fF and slew margin was 479.079 ps. The largest
shared reset load was 0.090243 pF.

The primary before/after comparison has one exception among
these 135 edits. `pw_delay_5380` is 317.638 µm from
`engine.core._1076_/D`. It gained at least 294.824 ps of hold
but cost up to 1,328.546 ps setup against a 1,300 ps estimate.
Setup there remained +2,007.566 ps. Across the full sequence
589 of 5,344 edited pins fell outside at least one quoted effect.
None missed the original 25 ps reserve. Use the measured replays
for the decision. Prospective prices alone would not support it.

The two graph audits had 375,399 edges per corner. All endpoint
signs agreed with the timer. Maximum hold discrepancy was 2.220 fs.
30 primary and 19 alternate setup observations exceeded the 10 fs
diagnostic band, by up to 2.672 fs beyond the band. The fixed
alternate graph had +27.16656775 ps of hold. Its sub-fs excess
above the new target is smaller than the diagnostic differences.
The primary setup crossing was predicted at 6.03789553%, earlier
than on `skew-02`. At a 20 ns core cycle, the fixed peer model
permits a clock-out to raw input of 31.9594006874 ns and requires
stability through 59.3651310062 ns. The actual peer is unmeasured.

### What survived the 135 edits?

On the projected row with ±100 ps launch error the 5% mixed
reset hold increased to **+6.40075105 ps**, now limited by
`engine.core._4366_/D`. At the design advance of 102 ps it
retains +4.40075105 ps. The new internal limit is the path
from `engine.frontend._1413_/Q` to `engine.frontend._1417_/D`.
Slow mixed setup is limited by reset to `engine.core._2918_/D`
at 5% and by `engine.core._2199_/Q` to
`engine.frontend._1102_/D` at 6%.

| Mixed wires before borrowing other locations | Derate | Hold (ps) | Setup (ps) | Missed hold | Missed setup |
| --- | ---: | ---: | ---: | ---: | ---: |
| Primary | 5% | +6.66040040 | +100.92611760 | 0 | 0 |
| Both | 5% | +3.72383165 | +87.71770330 | 0 | 0 |
| Primary | 6% | −2.47452460 | −95.71243310 | 3 | 8 |
| Both | 6% | −11.69230574 | −101.55129198 | 43 | 8 |

The primary 5% phase check found no negative sums among 52
opposing leaf pairs. With both extractions and the 1 ps reserve,
the 5% offset window is [−5.40075105, +2,433.500] ps within
the projected row and [+137.59924895, +2,297.450] ps across the
control. The latter misses aligned launch before guard by
136.599249 ps on reset, 14.786458 ps on bit 2 and 8.434026 ps
on bit 7. In the mixed 6% test, +250 ps nominal fixes those
external misses but leaves an internal hold failure of 3.999841 ps
and a setup failure of 101.551292 ps. A host offset cannot repair
either one. This is an independent-arc stress result.

`wide-guard-03` and `row-guard-03` have no failing pins. The
latter has at least **2.166 ps** extra across the 39 conditions,
including the 102 ps advance for the mixed test. This reaches
the ceiling predicted from sites on the earlier DEF. After
routing, the limiting hold pin is still `engine.core._1787_/D`
and the next has 2.227 ps. Extra setup is tightest on
`engine.frontend._1102_/D` with 7.654 ps. Here even a free
choice of ideal nonnegative data delays cannot improve that
upper bound. The fixed outputs allow 166.050 ps extra.

`calibration-guard-03` compares 5,265 observations against
`guard-drive-02`. The wider comparison finds two setup exceptions.

| Endpoint | Option | Distance (µm) | Least hold gain (ps) | Worst setup cost (ps) | Assumed cost (ps) |
| --- | --- | ---: | ---: | ---: | ---: |
| Core 1076 | ordinary buffer | 317.638 | 290.191 | 1,339.086 | 1,300 |
| Frontend 1102 | tandem position | 4.383 | 33.497 | 180.408 | 180 |

The first overrun is in the alternate slow MAX case at 6%.
The second is in the mixed slow case at 5%. The smallest
per-pin surplus for a price covering all 39 measurements is
+7.422 ps at the tandem site. A single price for the 124
ordinary buffers is **impossible** even at zero extra reserve.
The largest measured setup debit exceeds the least available
setup by 30.323 ps. This concerns one shared estimate. The routed
estimates at different pins vary.
At 5,915 of 5,916 unedited endpoints at least one reduced
bound changed. All 6,051 changed somewhere in the full table.

### Would more cells remove the host dependency?

Repeat the [private delay proof](#could-we-remove-the-remaining-host-requirement-across-rows)
on `guard-03`. Round down to fs and keep the same 39 checks, the
additional all-location input check and the same prices. The
original 137.59924895 ps lower bound becomes 137.600 ps. The
unchanged upper bound is 2,297.450 ps. The table gives minimum
nominal offsets for two routed starting points, in ps.

| Allowed edits on each register | `skew-02` | `guard-03` |
| --- | ---: | ---: |
| None | +139.314 | +137.600 |
| One entry, even the specialized prices everywhere | +106.953 | +106.453 |
| Integer-fs gain, setup cost at least three times gain | +61.471 | +70.238 |
| At least twice | +38.730 | +52.130 |
| At least equal, before imposing nonnegativity | −29.493 | −2.193 |

All four edit bounds are set by `engine.core._2914_/D`. There
are 108.646 ps left for a 106.453 ps deficit on `guard-03`.
At aligned launch 839 pins need improvement. Sixteen have no
affordable entry and four remain impossible even under the
two-for-one floor. At +106.453 ps the native plan still uses
132 cells, including a tandem price at a pin with no corresponding
placement rule. A single shared reset delay at equal price needs
137.600 ps of gain with just 86.717 ps of setup, so its own
offset floor is +50.883 ps.

**Prefer a measured launch specification before another route.**
The larger repair raised the internal hold margin but reduced
the setup available for changing reset. These limits apply to
the fixed-price models. They leave open changes to logic, branch
structure or the relative clock arrival.

```sh
python3 -B scripts/timing_offset.py --benchmark guard
python3 -B scripts/timing_offset.py --benchmark guard --screen-only --offset-fs 106453
```

### Where does the remaining margin run out?

Use two different derate tests. The direct OpenSTA experiment
uses coherent primary extractions of `guard-03`, zero macro
minima and the 4 ns maxima. It tested every pin at each of nine
corners. The first predicted setup crossing was at 6.03789553%.
The limiting path ends on `engine.frontend._1102_/D`. The
observed and predicted signs agreed on every hold and setup check.
The largest discrepancy outside the predicted band was 12.705 fs,
rounded up. None of these trials paid the additional 25 ps reserve.

| Timer derate | Minimum hold (ps) | Minimum setup (ps) | Negative setup observations |
| --- | ---: | ---: | ---: |
| 6.03% | +22.886 | +1.599 | 0 |
| 6.04% | +22.832 | −0.417 | 1 |
| 8.00% | +12.087 | −396.332 | 37 |

The second experiment changes the macro derate in the **mixed**
graph including both sets of resistances. Keep the projected parent
at 5%, the baseline driver and 6 fF output loads. As before, check
both the zero macro minimum and the earliest borrowed launch with
100 ps error. Keep the 4 ns maximum. At +250 ps nominal the controller
can only realize the quoted margin if the host can guarantee that
timing. Changing the launch does not move the setup limit here.

| `guard-03` window | Reserve (ps) | Last passing derate | Pass / fail (basis points) | Controlling check |
| --- | ---: | ---: | ---: | --- |
| Projected row, 0 ps | 1 | 5.254835869…% | 525 / 526 | Reset to core 4366, hold |
| All locations, +250 ps | 1 | 5.352660179…% | 535 / 536 | Frontend 1413 to 1417, hold |
| Projected row, 0 ps | 0 | 5.30202113…% | 530 / 531 | Reset to core 4366, hold |
| All locations, +250 ps | 0 | 5.48213227…% | 548 / 549 | Frontend 1413 to 1417, hold |
| Setup alone | 0 | 5.49437152…% | 549 / 550 | Core 2199 to frontend 1102 |

[The replay](../../scripts/timing_crossing.py) uses exact fractions.
It checks the arithmetic on the native graph at both endpoints of
the interval with seven copies of each timing unit. A changed pin,
polarity, launch or value fails the test. At each further sample
`t = n/d`, keep integer timing units by scaling the early and late
arcs with `95d − n` and `105d + n` and the intrinsic checks with
`d`. Keep the original clock and port budgets during partitioning,
then translate each class to the scaled interface. The
[projection theorem](../../Pinwheel/Timing/Crossing.lean) connects
this split computation to the existing affine path calculation.

Each class minimum is a concave function of the derate for a fixed
family of affine paths. A chord between passing and failing samples
gives a safe candidate. Evaluate that exact fraction on all three
graphs. If it still has positive slack, narrow the bracket and repeat.
Require an attained zero, nonnegative slack on every other class
and a strictly positive start. The path reaching zero may have been
hidden behind another path at 5%. At the root `a/b`, each path's
scaled slack obeys

```text
a × slack(n,d) = (a × d − n × b) × slack(0,1) + n × slack(a,b).
```

For `n ≥ 0` and `d > 0` this proves all paths pass up to the root.
The zero witness proves failure above it. The generated theorem
assumes coverage by the supplied lower bounds and attainment at the
edge. The kernel checks all 84 hold and setup entries (42 for setup
alone) and rejects a one-unit debit to the edge values. Native Lean
tested the adjacent whole basis points as well. Sixteen distinct
rates were needed on `guard-03`. These exact fractions describe the graph.
Their precision does not improve the source SDF.

```sh
python3 -B scripts/timing_crossing.py --benchmark guard
python3 -B scripts/timing_crossing.py --networks networks-guard-03 \
  --trial "$trial" --tag crossing-guard-03 --recheck
```

### A change of limiting path on the 85-edit chip

The `skew-02` experiment needed 23 rates. The initial chord from
5% to 6% for internal hold gave a conservative 5.01487628% limit
with a 1 ps reserve. Both location tests give the same later
boundary, **5.02004699…%** (5 + 15,718,665 / 784,090,907 percent).
Native propagation passes at 5.02% and fails at 5.03% on the
reserved test. A decision based on the chord alone would have
discarded a passing setting.

| Test | Last passing derate | Pass / fail (basis points) | Controlling check in the frontend |
| --- | ---: | ---: | --- |
| 1 ps reserve | 5.02004699…% | 502 / 503 | 1287 to 0919, hold |
| No reserve | 5.12826081…% | 512 / 513 | 0376 to 0802, hold |
| Setup alone, no reserve | 5.55964599…% | 555 / 556 | Core 2199 to frontend 1102, setup |

The two launches give the same numbers here because internal
paths limit both hold tests. This explains why `guard-03` is
preferable when additional hold margin is the priority. The cost
is a lower setup ceiling in both the coherent and mixed tests.
Neither design clears mixed 6%.

```sh
python3 -B scripts/timing_crossing.py --benchmark skew
python3 -B scripts/timing_crossing.py --benchmark guard --fast
```

### One host decision across the measured and mixed cases

The [contract check](../../scripts/timing_contract.py) intersects
the measured cases with the 5% mixed wire model. Its defaults are
20 ns, 250 ps uncertainty, nominal offset zero and ±100 ps error.
Charge 25 ps on the 198 measured 5% cases, zero on 72 additional
loaded 6% cases and 1 ps on the 42 mixed 5% class pairs. This makes
312 clock checks. They include alignment as a control and keep
the zero-minimum macro constraints. Offset and jitter apply to
data **and** reset. The 4 ns maximum stays fixed.

For each loaded test, subtract the exact earlier-edge arrival at
the vacant slot from each port hold. This reconstructs a common
reference for borrowing other input arrivals. Keep the two drivers,
two sets of load estimates, two resistance models, nine corners and
two rates. There are 1,296 such holds, plus 30 mixed holds. The
launch theorem checks each against both arrival profiles for its
port and cell corner at every included location. Separately keep
all 135 measured pad checks using their own early and late bounds.
Their minima can be taken independently because the two conditions
must hold for every observation. No load test substitutes for a
mixed graph. These families overlap in several settings but do
not cover their full Cartesian product.

The two native intersections check the input and clock constraints
in integer graph units. The portable kernel check has the entire
arrival table. It proves the resulting interval necessary and
sufficient under those assumptions for any integer period and
offset, natural uncertainty, extra guard and jitter. It rejects a
one-unit relaxation of either hold limit. The host conversion,
table identity and correspondence to timer paths are checked in
Python. A unit is 0.01 attoseconds. The timer readings used here
are rounded to whole fs. Precision of the arithmetic supplies no
physical error bound.

The `--quick` comparison uses the first reserve for intact 5%
tests, `--six-guard-ps` for loaded 6% and `--mixed-guard-ps` for
mixed 5%. Read the combined lines first. The other tables isolate
effects or test stronger hypotheses. In particular the 6% mixed
test is deliberately separate. The [stress proof](#a-combined-clock-and-pad-test)
also tests the measured 5% family on its own. Only input
timing moves with the host offset. The peer must still meet its
output and select requirements.

### Full replay of skew-02

`score-skew-02` reopened the lineage through the 85 edits and
the antenna correction. All 13 local checks passed with no
missing evidence. The measured reserve in this gate is 25 ps.
The design GDS SHA-256 is
`0b71b3955a6d8c2ad153f4ef4c6cd06fb67f2137d6938e7f8e0a0d60c9132c85`.
The 23-category antenna check was clean, LVS passed with
40 pairs, and the local Tiny Tapeout precheck passed. The
332 geometry and 21 pin-label categories returned zero markers,
as did the zero-area check. This result is local to the macro.

`stress-skew-02` repeated the assessment, checked the 198-case
table and compared the 100 ps advance with 72 separate loaded
measurements. With a 25 ps reserve, the clock alone has 0.203 ps
left on hold and 196.494 ps on setup.
With 100 ps launch error the selected-slot interval is
[−23.052, +2,435.400] ps. The full per-endpoint table prices an
extra private stage under the ordinary local menu. Here the
register ceiling is 27.167 ps at the same `_1787_` pin.

`contract-skew-02` adds the loaded 6% tests and the mixed
class and location checks. At 6% the 72 aligned, 72 advanced and
72 projected-row tests each gave hold +20.056 ps and setup
+19.639 ps. The projected-row 5% test and the all-location
+250 ps 5% test each gave +25.203 and +221.494 ps. The maximum
advance error was 1 fs. The independent combined proof has
**+0.15718665 ps** of extra hold and **+19.639 ps** of extra
setup at the default reserves. Its nominal intervals are
[−3.68606035, +2,433.500] ps on the projected row and
[+139.31393965, +2,297.450] ps across the control.
The latter fails the command at +139 ps and passes at +140 ps.

At 6%, borrowing all locations at +250 ps gives +20.056 ps
and +19.639 ps. The loaded 5% all-location lower bound before
reserve is +98.048 ps. The timer gave +0.952 ps at +99 ps,
−0.048 ps at +98 ps and −98.048 ps at zero. The same reset
path to `engine.frontend._0661_/D` controlled all three. At
zero offset 481 distinct endpoints failed in 2,366 observations.
Of these, 2,354 started on reset, eight on bit 2 and four on bit 7.

```sh
python3 -B scripts/timing_stress.py --benchmark skew --jitter-ps 100 --guard-ps 25 --require-pass
python3 -B scripts/timing_contract.py --benchmark skew --require row
python3 -B scripts/timing_contract.py --benchmark skew --fast --offset-ps 250 --require all
```

### Full replay of guard-03

The 135-edit derivative is the strongest local result at the
default reserves. `score-guard-03` passed all 13 checks with no
missing reports. The 23 antenna categories had no markers and
LVS paired all 40 circuits. The local Tiny Tapeout precheck passed,
including 332 geometry categories, 21 pin-label categories and
the zero-area test. These results belong to one streamout.

| Artifact | SHA-256 |
| --- | --- |
| `guard-03` ODB | `baf6e76b894ad1ae01b550abbd9962f2da172f1e12087bd75f0c668af66488b2` |
| `views-guard-03/design.gds` | `2a490f4a76476430fac18d8b6589bf18379849eb423703e6b593fad4226bda27` |
| `score-guard-03/report.json` | `c2d963709df466d944b9ad67def07d9b46ae2eefa52bb00b3d3c72673a5b5306` |

The 198 direct cases in `stress-guard-03` gave +27.166 ps hold
and +209.550 ps setup. At 25 ps reserve, the remaining clock
margins are +2.166 ps and +184.550 ps. With ±100 ps error, the
selected-slot nominal interval is [−22.465, +2,435.400] ps.
The 72 loaded 5% tests gave output hold +288.092 ps aligned and
+188.092 ps after advancing inputs by 100 ps. Worst output setup
was +5,049.549 ps. The 6% loaded tests left +22.615 ps hold and
+7.541 ps setup on the chip. Across the measured shifts the
prediction error was at most 1 fs.

| Loaded tests alone at ±100 ps, no reserve | Projected row D (ps) | All locations D (ps) |
| --- | ---: | ---: |
| 5% | −44.365 to +2,433.500 | +98.635 to +2,297.450 |
| 6% | −23.512 to +2,433.500 | +119.488 to +2,297.450 |

Replaying the per-port arrival envelopes in the timer at D = 0
on the row and D = +250 ps across locations gave the aligned
minima at both rates. Straddling the **5% measured** all-location
threshold, +99 ps gave +0.365 ps and +98 ps gave −0.635 ps on
`rst_n` to `engine.frontend._0661_/D`. Two observations failed
at that pin. At zero offset, 478 distinct endpoints failed in
2,310 observations. Reset caused 2,298, input bit 2 caused eight
and bit 7 caused four. Keep both failing reports under
`slots5-all-{98,0}-guard-03`. They test that the replay can
detect a real regression in the modeled launch assumption.

Adding the measured reserves and mixed-wire cases in
`contract-guard-03` changes the active constraint. The 312
checks leave **+2.166 ps hold** on `_1787_` self-feedback
and **+7.541 ps setup** at `_1102_`. The nominal input windows
are [−5.40075105, +2,433.500] ps on the projected row and
[+137.59924895, +2,297.450] ps across locations. The early
witness is now reset to `engine.core._4366_/D` in the mixed
graph, using the full profile at (1,16) and (26,19) respectively.
Input 5 limits the late edge at (1,18) and (24,19).
A zero offset clears the row. Across locations +137 ps fails
and +138 ps passes. This stronger bound depends on the graph
assumptions. It is distinct from the +98/+99 ps timer experiment.

```sh
python3 -B scripts/timing_replay.py --chip guard
python3 -B scripts/timing_contract.py --benchmark guard --require row --explain
python3 -B scripts/timing_contract.py --benchmark guard --fast --offset-ps 138 --require all
```

### Which input launches need to move?

The [per-input check](../../scripts/timing_ports.py) uses the same
312 clock conditions and asks for nine nominal offsets. For each
pin, group the three PVT channels, each with its own holds and
every included arrival. Require both borrowed profiles at each
location. Include all 135 direct pad controls in **every** group.
This last step is conservative for distinct offsets. Only the
worst pin in each direct case was retained. The loaded and mixed
tables have all the individual pin values.

The kernel computes each intersection and checks the window
theorem for any offset, clock charge and jitter. The tests corrupt
the bit-2 lower bound by one unit. A common offset check alone
could miss that error since reset dominates it. Intersecting the
nine windows again must reproduce the common bounds. Pick the
least nonnegative whole ps within each window and check the vector
natively, then count locations independently using their own two
profiles. The sample includes 51 occupied locations and the
projected vacancy. These counts say nothing about free area.

| Guarded launch at ±100 ps | Sampled locations passing all inputs |
| --- | ---: |
| All aligned, projected row only | 12 / 12 |
| All aligned, entire sample | 18 / 52 |
| Only reset at +138 ps | 19 / 52 |
| Reset +138 ps, bit 2 +70 ps, bit 7 +41 ps | 52 / 52 |

The lower bounds are +137.59924895 ps for reset, +69.849 ps for
bit 2 and +40.866 ps for bit 7. At alignment one location fails
only reset, four fail reset and bit 2, one fails reset and bit 7
and 28 fail all three. Bit 4 is closest among the six remaining
inputs with 1.553 ps left. On `skew-02` the least whole-ps
values for these three inputs are +140, +70 and +38.

Replay the three nonzero offsets on both polarities in the
timer. The six remaining offsets stay zero. Use the all-location
envelope and ±100 ps error. Each row below is a separate run
of 72 loaded tests covering 6,051 endpoints. All times are ps.

| Local run | Reset hold | Bit 2 hold | Bit 7 hold | Setup | Result |
| --- | ---: | ---: | ---: | ---: | --- |
| `pins5-split-guard-03` | 39.365 | 25.151 | 25.134 | 209.550 | Clears 25 |
| `pins6-split-guard-03` | 18.512 | 1.298 | 3.068 | 7.541 | Clears zero |
| `pins5-rst-guard-03`, only reset | 39.365 | −44.849 | −15.866 | 209.550 | Negative hold |
| `pins5-trim-guard-03`, each of the three 1 ps earlier | 38.365 | 24.151 | 24.134 | 209.550 | Misses 25 |

Bit 7 reaches `engine.frontend._0232_/D`. Bit 2 reaches
`engine.frontend._0229_/D` and takes over at 6%. Reset alone
leaves 12 negative observations on those two data pins. Moving
the three launches 1 ps earlier leaves eight observations below
the reserve with positive slack. Each shift prediction agreed
within 1 fs. The two failing runs wrote their reports before
the deliberate nonzero exit. The 5% direct timer does not
exercise the mixed-wire reset limit, which is stricter.

These minimal offsets are useful **boundary tests**. The
0.134 ps minimum excess is too small to justify a host target
from this evidence. Prefer more margin, for example a guaranteed
common +250 ps if available, and verify the actual waveforms.

```sh
python3 -B scripts/timing_ports.py --benchmark guard --scope row --require-pass
python3 -B scripts/timing_ports.py --benchmark guard --fast --offsets-ps 138 0 0 70 0 0 0 0 41 --require-pass
python3 -B scripts/timing_replay.py --chip guard --per-pin
```

### Test a host timing delivery directly

Use this when the upstream provider has earliest and latest input
delays. A single nominal offset at the raw pads is then unnecessary.
The [arrival check](../../scripts/timing_arrivals.py) takes **27
intervals**, one for each of reset and eight data inputs in each
of three process corners. Values are signed integer fs in the
`set_input_delay` convention relative to the clock of this macro.
Include both input polarities, parent variation and launch error.
Keep the same driver models, external loads, clock reference and
250 ps internal uncertainty. Review the reference and any external
driving-cell delay before using measured pin times. Changing a slew,
load, exception or extraction needs a new timing analysis.

The 312 fixed checks remain mandatory. Replace the 135 raw pad
offset controls with the following absolute arrival tests.

- Reuse 1,296 holds for the loaded 5% and 6% corners and 30
  mixed 5% holds from the [joint check](#one-host-decision-across-the-measured-and-mixed-cases).
- Recover the remaining direct 5% inputs from the timer. After
  setting earliest rise and fall to the supplied common minimum,
  the split-edge and collapsed-edge jobs coincide for each of the
  two drivers. Check the original jobs and SDC before reducing
  126 to 108 distinct jobs. This contributes 972 holds.
- For each path remove its original input minimum and apply the
  lower end of the interval. The threshold is the most demanding
  of the resulting constraints, including the same 25/1/0 ps
  reserves. Round inward to integer fs. The upper limit is the
  retained 4 ns maximum used for setup.

The native screen and kernel checks use all 2,298 input constraints.
On the fast corner the earliest allowed values for reset, input 2
and input 7 are **−513.450, −594.401 and −411.834 ps**. These are
times at the input-delay reference, distinct from the offset applied
upstream. The borrowed all-location profile at zero nominal offset
and ±100 ps launch error misses exactly those three inputs. The
projected row passes. So does the all-location projection at
+138 ps. The latter leaves only 0.40075105 ps of early margin.

```sh
python3 -B scripts/timing_arrivals.py --limits
python3 -B scripts/timing_arrivals.py --profile row --emit
python3 -B scripts/timing_arrivals.py --profile all --offset-ps 250 --require-pass
python3 -B scripts/timing_arrivals.py --arrivals "$host_tsv" --require-pass
```

Use the emitted TSV for the format. Supply measured intervals in
`$host_tsv` including all error allowances. A second jitter or
offset argument on a supplied file is rejected. The threshold
table itself is a boundary test. It provides no host measurement.
This check covers synchronous timing in the stated model. An
asynchronous reset release or external protocol with unconstrained
edges needs its own treatment.

### How much could clock changes buy?

The 6% independent-wire stress still fails on the guarded layout.
Would changing clock arrival alone fix even that case? Use all 6,039
registers on their 775 actual clock leaves. Read the assignment from
the gate netlist and check every connection against the DEF. Give each
leaf one additional delay shared across registers, paths and corners.
Keep port phase zero. Assume unchanged arcs, slews and common clock
prefixes. A change to the final clock edge affects **both** the Q
launch and the D capture at every attached register. This is an ideal
calculation on the routed timing graph. The GDS stays unchanged.

For a launch on leaf `a` and a capture on `b`, add `x[a] − x[b]` to
hold slack and the opposite to setup. Subtract the required reserve
and round down in fs, including on negative values. A hold path with
remaining budget `h` requires `x[b] ≤ x[a] + h`. Swap the leaf
indices for setup. The [Lean solver](../../Pinwheel/Timing/UsefulSkew.lean)
starts all delays at zero. Tightening one of these constraints raises
a lower bound on a leaf. Every iterate is below every feasible
nonnegative solution. If an iterate passes, it is the least such
schedule. Running out of iterations alone proves nothing.

Use the default driver and 6 fF. At each of three process corners
keep five coherent networks at 5%, then the mixed graphs with both
resistance sets at 5% and 6%. The 21 graphs retain the 25, 1 and
0 ps reserves respectively. Require both the zero-minimum macro
and projected arrivals with ±100 ps error. Keep the 4 ns maximum.
This is a different experiment from the [312 checks](#one-host-decision-across-the-measured-and-mixed-cases).

The [measurement loop](../../scripts/timing_skew.py) first recorded
11,546 necessary inequalities from winning paths. Its first 31-leaf
proposal missed mixed 6% hold by **40.0855683 ps** on the newly
exposed frontend path `_0281_/Q` to `_0707_/D`. Retain the
counterexample in `leaves-guard-03/pass-2.json`. Repropagate after
every proposal, then enlarge the table with new winners. The next
schedule closed the modeled miss. Six complete sweeps, including the
unchanged chip, produced 11,587 constraints. Each final schedule
survived every path in a fresh propagation. The table alone contains
necessary constraints. The reruns supply the feasibility evidence.

| Scheme | Grid (ps) | Extra reserve (ps) | Moved leaves | Largest shift (ps) | Minimum row offset (ps) | Minimum all-location offset (ps) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| `zero` | 0.001 | 0 | 37 | 101.552 | 56.629 | 199.629 |
| `stress` | 0.001 | 2.572 on mixed 6% | 45 | 104.124 | 61.773 | 204.773 |
| `balanced` | 0.001 | 1.715 on every graph | 43 | 103.267 | 60.059 | 203.059 |
| `coarse` | 5 | 2.259 on mixed 6% | 46 | 105.000 | 63.454 | 206.454 |

The latest offsets stay at +2,433.500 and +2,297.450 ps.
Even on the projected row the shift cannot keep nominal launch
aligned. In mixed 6%, reset to core `_4989_/D` has 3.80595072 ps
of row hold, while reset to `_2914_/D` needs 60.43362416 ps
of setup improvement. Both capture on leaf 592. Delaying that leaf
improves setup but hurts hold. At whole fs precision this forces at
least 60,434 − 3,805 = 56,629 fs later launch, even allowing signed
clock changes.

#### Why the clock margin is so small

Three fast hold paths form a cycle. Each constraint bounds the
capture phase minus the launch phase. Adding the three inequalities
cancels every phase.

| Frontend path | Leaves | Graph | Budget after reserve (fs, rounded down) |
| --- | --- | --- | ---: |
| `_1550_/Q` to `_1554_/D` | 186 → 185 | Mixed 6% | −2,741 |
| `_1159_/Q` to `_1358_/D` | 185 → 187 | Mixed 6% | 2,880 |
| `_1399_/Q` to `_1031_/D` | 187 → 186 | Primary MIN 5% | 5,006 |

The sum is 5,145 fs. Sharing it across the two stressed legs
permits at most 2,572 whole fs each. Sharing it across all three
permits 1,715 fs each. On a 10 ps grid even a zero extra reserve
gives budgets of −1, 0 and 0 ticks. A negative sum rules out
every assignment on that grid. The kernel proofs use free signed
clock phases, so allowing earlier clocks cannot evade these bounds.

[ClockError.lean](../../Pinwheel/Timing/ClockError.lean) accounts
for a further independent static error of up to `r` per leaf. A
shared leaf pays nothing. A path between two distinct internal
leaves needs `2r` additional room because either end can have
the adverse sign. Even though all three worst assignments cannot
happen together, every individual edge must pass its own worst
assignment. Keep the original reserves and +250 ps nominal launch.

| Phase grid | Necessary upper bound per leaf | Matching schedule on the 21 graphs |
| --- | ---: | --- |
| 1 fs | ±857 fs | `balanced` |
| 1 ps | ±629 fs | Upper bound only |
| 2 ps | ±503 fs | Upper bound only |
| 5 ps | ±3 fs | `coarse` |

For each grid Lean checked the ceiling. Trying to prove a
one-fs tighter bound from the same cycle failed on every grid.
For the two matching schedules, the full graphs supplied the
additional evidence for feasibility. The 5 ps schedule leaves only 6.90245 fs beyond the primary
MIN request. This is smaller than some discrepancies between
the fixed graph and timer. The calculation gives **no basis for
implementing these phase shifts**. It explains why the data-path
repair and an actual host timing budget remain the priority.

```sh
python3 -B scripts/timing_skew.py --benchmark guard --explain
python3 -B scripts/timing_skew.py --benchmark guard --fast --delays balanced
```

The fast version stops searching once it finds a strictly negative
cycle. On this machine it took about half a second versus 5.7 s
with the full pass count. The full check retained the original
four schedules and byte-identical kernel proof and control logs.
Its [tests](../../test/test_timing_skew.py) include all 729
three-vertex graphs with an absent, +1 or −1 directed arc
between every pair of distinct vertices.

## Streamout control

Re-exporting the original ODB with the December PDK yielded the exact
DEF, gate Verilog, formatted LEF and full CDL. The GDS differs after
timestamp normalization. [KLayout comparison](../../scripts/timing_gds_control.py)
found four additional `Cont.drawing` boxes on layer 6/0 of
`sg13cmos5l_a21oi_1`, instantiated 63 times. Adding exactly those boxes
to an in-memory reference copy made the complete hierarchy compare
equal at zero tolerance. Neither file was modified. The December
streamout needs fresh physical checks even when the top is unchanged.

## What changes for a returning bit

Hold delays consume time on the external interface. The
[raw input study](streaming-8x4-raw-input-capture-20261203.md#spi-and-jtag-return-data-budget)
uses clock output `uio_out[1]` and data input `ui_in[3]` for the
repeating SPI and JTAG bits. A data edge E normally uses a raw sample
from E−2. Require the intended bit at both E−3 and E−2 to allow one
edge of ambiguity. For an interval of five core periods after launch
the two samples are at 40 and 60 ns. The first bit, a peer's output
enable timing, stalls and clock-domain crossing require separate care.

The [path reader](../../scripts/timing_peer.py) selects the two
clock-output transitions from `engine.core._2106_/Q` and the two
input transitions to `engine.core._2263_/D` in every verified
stock partition. For each of the 18 × 18 input and output pairings,
take the sum S of both setup slacks and the raw pin hold slack H
translated to a zero minimum. This permits different controlling
corners on the two legs. Each setup observation already charges a
4 ns external maximum in the 20 ns period. Subtracting S from twice
16 ns gives the on-chip allowance. Do not subtract 4 ns again.

[Aperture.interval](../../Pinwheel/Timing/Aperture.lean) proves
necessary and sufficient bounds for **all** sample times in any
ordered interval under these assumptions. For the five-period
example the external delay from the macro's outgoing clock to valid
data at its input must be at most `40 − (32 − S) − 2g` ns, and
that bit must stay valid through `60 − H + g` ns from the original
core launch. The first bound includes propagation through both
legs of the parent, pads, board and peer response. A reserve g is
charged at each setup boundary and at input hold. These are
requirements on the environment. No external device, board timing
or metastability probability was measured.

| Stock model, zero guard | Raw hold (ps) | Available external delay (ns) | Stable through (ns) |
| --- | ---: | ---: | ---: |
| Frozen | −384.356 | 35.799 | 60.384 |
| Protected | +405.204 | 33.861 | 59.595 |
| 43-buffer margin | +405.106 | 33.856 | 59.595 |
| Output repair | +664.959 | 32.001 | 59.335 |

Numbers are rounded for reading. Use the exact integer query for a
limit. Increasing the programmed launch interval by one core period
adds 20 ns to both deadlines. This does not change same-edge hold.
The model uses the stock 6 fF load and driver. The older frozen
study used different constraints and loading.

## A combined clock and pad test

Use the [direct measurement certificate](../../scripts/timing_stress.py)
to test whether a common reserve survives all of the following cases at
20 ns, 250 ps clock uncertainty and 5% macro derating. Keep the 4 ns
maximum input and output budgets fixed, even when querying a different
clock. Every case covers 6,051 endpoints and both timing checks.

| Family | Cases | Measurements |
| --- | ---: | --- |
| Macro | 54 | Two resistance models, three input profiles, nine corners |
| Aligned pads | 45 | One unscaled and four stressed parent projections, nine corners |
| Zero output minimum | 27 | Macro edge and both stressed drivers using the earlier edge, nine corners |
| Loaded outputs, after output repair | 72 | Zero output minimum, two drivers, two resistance models, two load sets, nine corners |

Exclude the deliberately shifted pad cases, the original 200 ps
uncertainty run and the deliberate boundary failures. The first
126 cases have 63 projected pad cases on the primary resistance
model and 63 macro cases. With both sets of return loads there
are 198 cases, 135 with pad projections. These are engineering
tests. Some share identical parasitics or controlling paths.

For each row, take the global hold and setup minima.
For each pad-driven row also take the worst measured
data or reset hold and the gap between the 4 ns maximum and the
latest projected input. Call the four overall minima H, S, A and L.
For clock period P, uncertainty U, common slack reserve G and
independent pad timing error bounded by ±J around offset D,
require alignment and all times between D−J and D+J. The
conditions in ps are

    U + G ≤ 250 + H
    P − U − G ≥ 19,750 − S
    U + G + max(0, J − D) ≤ 250 + A
    max(0, J + D) ≤ L

At zero pad error every global check must pass. An early launch can
reduce only the affected input holds. A late launch must remain
within the 4 ns maximum already used for setup. Enable is outside
the shifted group. The two intersections in `Closure.joint` make
these conditions necessary and sufficient under the given bounds.
The kernel checks both tables and rejects a 1 fs relaxation of each
hold threshold. The statement is over integer fs, fixed arcs and
the tabulated OpenSTA observations. It does not account for new
slews, new path exceptions, duty-cycle changes, changed wiring or
delay model error. Pulse and electrical checks apply at the measured
settings alone.

The generated `phase` and `radius` proofs also solve for D. Use
integer femtoseconds. With A in fs put a = 250,000 + A − U − G
and b = L. Once alignment passes, all allowable offsets satisfy
**J − a ≤ D ≤ b − J** and every integer in this range works.
The best J at D = 0 is min(a, b). With a freely chosen offset
the exact limit is ⌊(a + b)/2⌋. Choosing ⌊(b − a)/2⌋ attains it.
The kernel checks the existence and impossibility directions.
Changing the launch offset cannot rescue a failed alignment
control. These calculations assume the host can actually supply
the requested timing.

### How much does slot placement change the timing budget?

The [slot replay](../../scripts/timing_slots.py) borrows traces
from the occupied blocks on the December control. The wrapper
SPEF contains 51 instances with 18 mux inputs each. Eleven
use the same row as the vacant block (1, 17). Reconstruct all
1,530 SDF paths from the ten pads to clock, reset and data at
these slots across three PVTs. Require the correct side of
the controller, row, block, bit, positive-unate gates and final
receiver for each. Check the vacant reference separately against
the exact [original projection](#what-reaches-the-selected-slot).

There are two perturbations per slot.

- Keep the unloaded final AND delay of the vacant slot and
  substitute the first eleven terms from the occupied route.
- Use all twelve terms from the occupied route, including its
  own AND delay, and the final wire to the buffer input.
  Each of these wires reads 0 ps at the archive's precision.
  Charge the extra half ps of rounding to clock and data anyway.

At 5% parent spread combine the late rising clock and earliest
data edge at the **same** slot. Use the corresponding opposite
extrema for setup. Take the worst of these signed differences
over slots, retaining the controlling pair. Include the vacant
slot in both experiments. The complete perturbation includes
the prior user's loading in the final AND delay. The subsequent
Pinwheel driver model is kept fixed in both tests. Borrowing
these timings tests sensitivity to the arrival constraints.
It does not calculate a new loaded cell delay or slew.

For each collapsed input profile, translate measured hold by
the difference in earliest arrival, without changing the macro
clock, input maximum or any internal timing. Check the 4 ns
limit against the new latest arrival. This gives 162 pairs
of constraints per experiment, from two drivers, nine corners
and nine ports. The [launch theorem](../../Pinwheel/Timing/Launch.lean)
checks the common window **before** reducing the arrival and
hold inputs. For each of 27 port and PVT groups, the input
contains the reference arrival, six holds and 24 or 104 spans.
The kernel proves the equivalence for every pairing and every
launch in the allowed interval. This covers 3,888 or 16,848
pairings per layout, including the repeated vacant sample.
It rejects an extra 1 fs of early allowance. The SDF reading,
identities, original timer values and fixed-delay hypothesis
remain external premises.

| Chip | Same-row launch range (ps) | All-row launch range (ps) |
| --- | ---: | ---: |
| `margin-02` | 581.734 to 2,433.500 | 683.759 to 2,297.450 |
| `return-01` | 95.605 to 2,433.500 | 238.605 to 2,297.450 |
| `aperture-01` | −18.794 to 2,433.500 | 124.206 to 2,297.450 |
| `drive-01` | −18.795 to 2,433.500 | 124.205 to 2,297.450 |
| `widen-02` | −19.944 to 2,433.500 | 123.056 to 2,297.450 |
| `skew-02` | −19.952 to 2,433.500 | 123.048 to 2,297.450 |

These are nominal offsets **for data and reset** including
25 ps input reserve and ±100 ps launch uncertainty. On `drive-01`
the nearest early limit comes from reset at (1, 16) in the
same-row set and (26, 19) in the whole control. The latest
limits come from bit 5 at (1, 18) and (24, 19). The all-row
interval excludes zero. It would take a guaranteed offset to
use it. If alignment is also required that experiment fails.
A real slot can be outside either sample. Retain the requirement
for its own timing and a host contract.

For `widen-02` the original vacant projection admits −23.044
to +2,435.400 ps. Full reset at (1, 16) costs an additional
3.100 ps, and at (26, 19) an additional 146.100 ps. The full
data-bit-5 trace tightens the late end by 1.900 or 137.950 ps.
All four witnesses agree with `drive-01` in identity. At zero
nominal offset a 100 ps advance still gives +44.944 ps on
the earliest same-row input, but the whole-control extrapolation
predicts −98.056 ps. These figures are predictions for fixed
receiver models. Test the signs independently in the timer.

With the same guards, the original projected input range on
`skew-02` is −23.052 to 2,435.400 ps. The earliest and latest
controlling inputs on the row and whole sample are unchanged.
The earliest allowed offset is only 8 fs lower than on
`widen-02`. In the intact test the minimum reset path is to
`engine.frontend._0661_/D`, not one of the added core targets.
The effect is larger under independent arc variation.

### Test changes in the controlling launch

Use a signed advance for each input, with the same value on
rise and fall. At each parent PVT, take the difference between
the control's earliest edge and the new earliest edge. Add the
launch error and subtract the nominal offset. Retain the separate
latest check for each pin. A positive value moves launch earlier.
Leave enable unchanged.

Let `h` be an old endpoint minimum, `q` its old winning launch,
and `r` the winner after the change. For a fixed circuit and
advance function `a`, the new minimum `x` must satisfy

```text
h − a(r) ≤ x ≤ h − a(q).
```

The old winning path gives the upper bound. Reversing the
shift on the new winner gives the lower bound. The
`Launch.winners` theorem includes changed winners and opposing
shifts. In addition
check every launch's own minimum, every setup value and the
exact global minimum to 5 fs. For a prediction that delays some
launches, require a surviving witness for the global minimum
before starting the direct test. Reapply the two receiver load
sets and the two resistance calculations at the shifted arrivals.
Keep the three slot controls separate from the uniform 100 ps
early check.

## How much further can register-only repairs go?

For each of the 6,039 D inputs, retain the minimum hold h and
minimum setup s across every case in the comparison, even when they
come from different paths. Leave the 12 timed outputs fixed. For one
cell with net hold gain at least a and setup cost at most b, the
largest guaranteed common reserve at that pin is min(h + a, s − b).
Include doing nothing. Maximize over the supplied catalogue and
then take the smallest such result across pins. Compare against
an ideal nonnegative delay of any integer number of femtoseconds
on all paths into that register. Its exact optimum is
min(s, ⌊(h + s) / 2⌋). The output floor applies separately.

[Reserve.lean](../../Pinwheel/Timing/Reserve.lean) proves both
directions, including the reduction of all cases to two minima.
For these common cell options a harder pin in both coordinates
can represent an easier pin. The [benchmark](../../scripts/timing_capacity.py)
groups the measured rows and passes **all** pairs to Lean.
The kernel checks the grouping, both claimed optima and an attempted
1 fs overclaim for each. The native solver independently runs the
requested reserve and checks every cell choice against the input
data. The result assumes independent net effects and free choice
of cells. Placement, connection sharing, simultaneous load changes
and electrical restrictions can make this optimistic. Conservative
costs can also reject a cell that would have worked.

The frozen table uses the original 18 observations per pin under
the two constraint sets. Just 18 pairs suffice as representatives
of the 6,039 D windows. The cell estimates give **26.517 ps**
at `engine.frontend._1100_/D` compared with an ideal **277.552 ps**
at `engine.frontend._1105_/D`. At 15 ps the portable screen
matches all 6,039 decisions of the first compact route, including
879 unchanged, 4,986 ordinary and two nearby buffers, and 172 D1
delays. Fifteen calls on the reduced windows with the binaries
already built took 20.6–26.5 ms each, median 21.3 ms, including
temporary table writing, process launch and independent verification.
This time excludes loading the raw reports and kernel checking.

## Local iteration

Run `python3 -B scripts/check-timing.py` from the repository root to
build the three native Lean programs, exercise the [portable checks](../validation.md)
and replay the tracked measurements and kernel proofs. No local
chip files or CAD installation are needed. After the build, use
`python3 -B scripts/check-timing.py --quick` for a rerun with the
screen and graph executables. Compare zero-minimum macro profiles and the
remaining allowances after guard on the combined tables. Change
the budget with `--period-ps`, `--uncertainty-ps`, `--guard-ps`,
`--jitter-ps` and `--offset-ps`. Use
`python3 -B scripts/timing_budget.py --compare` to isolate changes
to the macro minima.

```sh
for chip in frozen protect margin return
do
  python3 -B scripts/timing_budget.py --benchmark "$chip" \
    --min-input-ps 0 --min-output-ps 200 --uncertainty-ps 265
  python3 -B scripts/timing_proof.py --benchmark "$chip" --profile edge
done
python3 -B scripts/timing_launch.py --benchmark margin --guard-ps 25 --jitter-ps 100
python3 -B scripts/timing_slots.py --benchmark drive
python3 -B scripts/timing_peer.py --benchmark margin --cycles 5 --guard-ps 25
python3 -B scripts/timing_capacity.py --benchmark frozen --guard-fs 15000 \
  --screen-only --pin engine.frontend._1100_/D
python3 -B scripts/timing_capacity.py --benchmark frozen --guard-fs 30000
python3 -B scripts/timing_cut.py --benchmark return
python3 -B scripts/timing_cut.py --benchmark aperture --require-pass
python3 -B scripts/timing_mixed.py --benchmark aperture
python3 -B scripts/timing_phase.py --benchmark drive
```

Use `--timing "$timing"` in place of `--benchmark frozen` on
`timing_capacity.py` to recompute the 18-case summary from checked
logs. In a `-pins.tsv` file each line labels the first of up to 16
successive pins in sorted order. Each remaining field is a pair of
signed hold and setup minima in fs. The register ranges and the
full pin-list hash are checked on read. The 15 ps frozen example
also requires the saved digest over every choice, including keep.

The [fixtures](../../test/fixtures/streaming-8x4-timing/) preserve the
exact `classes.tsv` from `budget-ref-03`, `budget-protect-01` and
`budget-margin-02`, plus `budget-return-01` for the output repair.
Each row gives the corner, launch group, capture type, transition
count, hold minimum, capture with transition, launch, then the same
three fields for setup. Minima use 100,000,000 units per ps. Compare
the fixtures byte for byte against the source tables when available.
They make the fixed-arc query and kernel replay reproducible. Auditing
the path reductions and physical timing also needs the local runs.
The `-launch.tsv` fixtures use one row per case and channel followed
by signed hold and remaining late allowance in fs.
The `-stress.tsv` rows are profile, corner, H, S, A and L in fs,
hold launch and destination, setup destination, earliest limiting
input and destination and the input with the smallest late allowance.
A dash marks an inapplicable field. The four limits can come from
different events. Cross-check the chip minima against `-pins.tsv`
and all 36 shared cases against the channel limits in `-launch.tsv`.
The kernel checks the numerical bounds. The local replay reads the
path labels and observations again from the timer. A tracked table
on its own cannot establish the physical path.
The `-peer.tsv` rows are corner, polarity, raw input hold at zero
minimum, raw input setup and clock output setup in graph units.
Use `--budget budget-margin-02 --benchmark margin` together on
`timing_peer.py` to check the compact rows against the original
endpoint partitions before checking the proof.

For a measurement start with the
[December workspace](streaming-8x4-submission-20261226.md#receipts).
The paths below refer to the retained input copies. Use fresh tags in
`build/lean-timing/` each time. Preserve the source run, the approved
tool images and the local evidence bundle. All native runs share
`heavy.lock`. Run commands separately and inspect the outcome of
each stage before starting the next one.

```sh
ready=build/readiness/20261226
deps="$ready/dependencies"
timing=build/submission/entry-20261226-01/current/timing
base=8x4-hold-cap-20261107/trial-02
trial="$ready/inputs/frozen-evidence/$base"
odb="$ready/inputs/bundle/evidence/build/$base/trial.odb"
root=build/lean-timing
run=example-01
python3 -B scripts/timing_route.py prepare --timing "$timing" --tag "$run" \
  --scope all --share 6 --slide 3 --catalogue local --guard-fs 15000 \
  --adjustment 0 --guide-um 150
```

Preparation checks the frozen logs and runs the Lean screen. To try
different delay hypotheses, copy `options.tsv` to a new file and run
`.lake/build/bin/timing_screen "$root/$run/matrix.tsv" OPTIONS.tsv 15000`.
Each option is one tab-separated row with a name, minimum gain and
maximum cost in fs. A changed hypothesis needs its own catalogue,
preparation, route and measurements to support a physical claim.

```sh
python3 -B scripts/timing_route.py run --timing "$timing" --tag "$run" \
  --odb "$odb" --deps "$deps"
python3 -B scripts/timing_measure.py run --attempt "$run" --timing "$timing" \
  --trial "$trial" --deps "$deps"
python3 -B scripts/timing_measure.py review --attempt "$run" --timing "$timing" \
  --trial "$trial" --tag "$run-review"
python3 -B scripts/timing_logic.py --attempt "$run" --timing "$timing" \
  --deps "$deps" --tag "$run-logic"
python3 -B scripts/timing_interface.py --attempt "$run" --review "$run-review" \
  --trial "$trial" --deps "$deps" --tag "$run-interface"
```

For the original chip, replace the first three commands with
`python3 -B scripts/timing_measure.py reference --trial "$trial" --timing "$timing" --deps "$deps" --attempt "$run"`
using another unused name. Skip `timing_logic.py` and omit `--review` for that reference in the
interface, transition and graph jobs. The existing gate equivalence
result in the submission rehearsal belongs to that original netlist.

To repeat the two follow-up passes on compatible measured data, use the
first command after the initial review and interface run. Set `run` to
the resulting tag and repeat measurement, review, logic and interface
checks. Use the second command only with the new review and observed
antenna failures on previously split data nets. Again update `run` and
repeat the physical measurements and comparisons.

```sh
python3 -B scripts/timing_detour.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --trial "$trial" --timing "$timing" --deps "$deps" \
  --finish-guard --guide-um 100 --threshold 0.08 --tag "$run-channels"
python3 -B scripts/timing_detour.py --attempt "$run" --review "$run-review" \
  --protect --timing "$timing" --deps "$deps" --guide-um 100 --tag "$run-protect"
```

```sh
python3 -B scripts/timing_transitions.py --attempt "$run" --review "$run-review" \
  --tag "$run-arcs" --deps "$deps"
python3 -B scripts/timing_graph.py --attempt "$run" --review "$run-review" \
  --tag "$run-graph" --transitions "$run-arcs" --audit --worst 3 \
  --trace engine.frontend._1439_/D --trace engine.frontend._0246_/D
python3 -B scripts/timing_budget.py --attempt "$run" --review "$run-review" \
  --graph "$run-graph" --interface "$run-interface" --trial "$trial" --tag "$run-budget"
python3 -B scripts/timing_budget.py --tag "$run-budget" --query \
  --min-input-ps 0 --min-output-ps 200
python3 -B scripts/timing_proof.py --budget "$run-budget" --tag "$run-proof"
```

The query only needs the saved table, report and matching executable.
Defaults are 20,000 ps period, 250 ps uncertainty and 4,000 ps on
both input and output min and max delays. The earliest permissible
input time at each channel is a lower bound from hold alone. Check
the internal and setup results independently.

Use a fresh output tag at every step. For the protected route the
following commands use the final `run`, its measured interfaces and
the native replays above. The uncertainty experiment is a diagnostic
with an intentional failing control. The assessment below requires
the non-stressed design to clear every engineering check.

```sh
python3 -B scripts/timing_limit.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --budget "$run-budget" --trial "$trial" \
  --deps "$deps" --tag "$run-limit"
python3 -B scripts/timing_resistance.py --attempt "$run" --timing "$timing" \
  --trial "$trial" --deps "$deps" --tag "$run-itf"
python3 -B scripts/timing_views.py --attempt "$run" --timing "$timing" \
  --trial "$trial" --deps "$deps" --tag "$run-views"
for check in enclosure grid layout precheck
do
  python3 -B scripts/timing_views.py "--$check" "$run-views" \
    --timing "$timing" --deps "$deps" --tag "$run-$check" || break
done
python3 -B scripts/timing_assess.py --attempt "$run" --review "$run-review" \
  --trial "$trial" --timing "$timing" --logic "$run-logic" --graph "$run-graph" \
  --transitions "$run-arcs" --interface "$run-interface" --budget "$run-budget" \
  --proof "$run-proof" --resistance "$run-itf" --views "$run-views" --grid "$run-grid" \
  --layout "$run-layout" --enclosure "$run-enclosure" --precheck "$run-precheck" \
  --tag "$run-score" --require-all
```

Without `--tag` the last command is read-only. It reopens the route
history and timing observations, regenerates the graph in memory against
the saved rows, repeats the fast native checks, recomputes every class
and rechecks the kernel theorem and physical receipts. A budget prediction outside 100 fs
of the direct measurement or any sign change fails this replay. That
tolerance only checks agreement. Negative slack always fails.
`--require-all` also requires the measured setup and hold minima
to reach the route's requested reserve across both resistance models.

Once a complete assessment has been saved, use this shortcut to check
every named input hash, repeat the local readbacks and require the
result to match the saved assessment.

```sh
python3 -B scripts/timing_assess.py --replay "$run-score" \
  --trial "$trial" --timing "$timing" --require-all
```

The derate experiment is separate. Save the predictions before
running the independent timer. The challenge selects the adjacent
hundredths of a percentage point around each predicted crossing.

```sh
python3 -B scripts/timing_derate.py --attempt "$run" --review "$run-review" \
  --graph "$run-graph" --budget "$run-budget" --tag "$run-sweep"
lake build Pinwheel.Timing.Sensitivity
python3 -B scripts/timing_derate_proof.py --forecast "$run-sweep" --tag "$run-cut"
python3 -B scripts/timing_derate.py --attempt "$run" --review "$run-review" \
  --forecast "$run-sweep" --interface "$run-interface" --trial "$trial" \
  --deps "$deps" --tag "$run-crossings"
```

For the additional pad projection supply the December 25 parent
archive directory and the replayed selector wrapper. Omit `--deps`
to recheck the saved measurement without running a container.

```sh
python3 -B scripts/timing_parent.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --budget "$run-budget" --trial "$trial" \
  --assets "$ready/parent-run-98" --selector "$ready/selector-05" \
  --deps "$deps" --tag "$run-pads"
```

To derive the host launch window and test the cost of eliminating the
offset, use the new eight-profile measurement. The first command
generates a proof, the second checks the per-channel timing estimates.
Repeat the complete verification flow on any resulting derivative.

```sh
for test in launch ingress; do
  python3 -B "scripts/timing_$test.py" --attempt "$run" --review "$run-review" \
    --interface "$run-interface" --budget "$run-budget" --trial "$trial" \
    --projection "$run-pads" --tag "$run-$test"
done
```

Use `--extend "$run-ingress"` only for a complete proposal. When
reset is the only missing channel, check the chain on the netlist
and screen the register destinations. The local leaf pass requires
a failed register-only input choice and uses only the checked D3, B
estimate. Each route must pass independent readback and measurement.

```sh
python3 -B scripts/timing_reset.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --trial "$trial" --deps "$deps" --tag "$run-reset"
python3 -B scripts/timing_ingress.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --budget "$run-budget" --trial "$trial" \
  --projection "$run-pads" --reset-study "$run-reset" --tag "$run-split"
python3 -B scripts/timing_ingress.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --budget "$run-budget" --trial "$trial" \
  --projection "$run-pads" --reset-study "$run-reset" --reset-leaves --tag "$run-leaves"
python3 -B scripts/timing_detour.py --attempt "$run" --tag "$run-aligned" \
  --timing "$timing" --trial "$trial" --deps "$deps" --guide-um 100 \
  --extend "$run-leaves"
```

For the early host trial add `--host-early-ps 110` to the leaf
screen, then repeat with `--long-leaf` and a fresh tag. Never route
an incomplete selection. Compare residuals on the placed input
variant with `--feedback` and the tag of the chosen screen.

Use the separate output challenge on a measured derivative with
matching timing, projection and budget. The measurement saves the
zero-output prediction from the native table first. Recheck by
omitting `--deps`.

```sh
python3 -B scripts/timing_output.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --budget "$run-budget" --trial "$trial" \
  --projection "$run-pads" --deps "$deps" --tag "$run-output"
```

If both drivers have been measured, the registers pass, and the
screen recommends adding delays, test that choice in a fresh attempt.
Require a complete assessment of the result.

```sh
python3 -B scripts/timing_detour.py --attempt "$run" --tag "$run-return" \
  --timing "$timing" --trial "$trial" --deps "$deps" --guide-um 100 \
  --outputs "$run-output"
```

Update `run` to the output-repaired attempt. Repeat the measurement,
projection and zero-minimum challenge. Check the combined effect of
both resistance models and projected output loading. Use the same
two archives as for the pad study. Omit `--deps` to replay.

```sh
assets=build/readiness/20261226/parent-run-98
python3 -B scripts/timing_load.py --output "$run-output" --resistance "$run-itf" \
  --trial "$trial" --assets "$assets" --deps "$deps" --tag "$run-load" --guard-fs 25000
python3 -B scripts/timing_load.py --output "$run-output" --resistance "$run-itf" \
  --trial "$trial" --assets "$assets" --deps "$deps" --tag "$run-early" --guard-fs 25000 \
  --aligned "$run-load" --early-ps 100
python3 -B scripts/timing_select.py --attempt "$run" --logic "$run-logic" \
  --corpus build/submission/entry-20261226-01/behavior --deps "$deps" --tag "$run-select"
```

Reconstruct the input sample from the control archive with the first
command below. The second applies the same-row experiment to all
72 output-load cases on an earlier verified chip. Replace `row`
with `all` for the cross-row stress. Add `--offset-ps 250` to
test an explicit 250 ps nominal launch instead. Always supply a new
tag for each experiment. A missed guard returns nonzero after
saving the report. For 6% macro derating pass `--derate-pct 6` on
both the aligned and shifted run and point at that aligned result.

```sh
python3 -B scripts/timing_slots.py --benchmark drive --assets "$assets" \
  --selector "$ready/selector-05"
python3 -B scripts/timing_load.py --output "$run-output" --resistance "$run-itf" \
  --trial "$trial" --assets "$assets" --deps "$deps" --tag "$run-row" --guard-fs 25000 \
  --aligned "$run-load" --early-ps 100 --slots row
```

To check the complete aligned envelope on a measured chip, use its
own score, pad projection and output challenge. Use the uniform
advance in `--shifted`. For the 126-case control omit `--load`,
`--assets` and `--shifted`. Use zero jitter on the return control.
Supply `--recheck`
to verify a saved result. `--require-pass` makes a missed budget fail
the command even if the proof of its limits is valid.

```sh
python3 -B scripts/timing_stress.py --score "$run-score" --trial "$trial" \
  --timing "$timing" --projection "$run-pads" --output "$run-output" \
  --load "$run-load" --assets "$assets" --shifted "$run-early" \
  --tag "$run-stress" --guard-ps 25 --jitter-ps 100 --require-pass
python3 -B scripts/timing_capacity.py --stress "$run-stress" --guard-fs 30000
```

Only use the incremental reserve pass on a complete, measured route.
All new cells must fit in passive slots. Update `run` to the resulting
tag and repeat all measurements and checks from the routed design.

```sh
python3 -B scripts/timing_reserve.py --attempt "$run" --review "$run-review" \
  --interface "$run-interface" --resistance "$run-itf" --trial "$trial" \
  --guard-ps 25 --tag "$run-reserve"
python3 -B scripts/timing_detour.py --attempt "$run" --reserve "$run-reserve" \
  --trial "$trial" --timing "$timing" --deps "$deps" --guide-um 100 \
  --tag "$run-margin"
```

For the feedback pass, measure and review the margin attempt first.
Repeat both commands from its **parent** with fresh destination tags.
Add `--feedback "$run-margin-review"` to `timing_reserve.py` and pass
the new screen tag to `--reserve`. A mismatched route, parent ODB,
previous selection or target fails the screen.

One graph can then be replayed locally with the native executable and
any chosen endpoint names. For example, the command below prints the
complete result on stdout and the requested path witnesses on stderr.

```sh
corner=stock-MAX-nom_fast_1p32V_m40C
.lake/build/bin/timing_graph "$root/$run-graph/$corner/graph.tsv" engine.core._0661_/D
```

After the output repair, regenerate the marked graph table with
the same derate prediction as the direct challenge. Use `--recheck`
to replay it. Only a complete passing screen can start a resize.
The resize uses a separate run directory and must repeat the entire
measurement sequence. The projection file supplies only its pinned
parent paths.

```sh
python3 -B scripts/timing_cut.py --attempt "$run" --review "$run-review" \
  --graph "$run-graph" --transitions "$run-arcs" --derate "$run-sweep" \
  --projection "$run-pads" --tag "$run-bypass" --require-pass
python3 -B scripts/timing_detour.py --attempt "$run" --resize "$run-bypass" \
  --timing "$timing" --deps "$deps" --guide-um 100 --tag "$run-resized"
```

After repeating the measurements and cut experiment on the resized
chip, match the two cut runs. Use the same screened buffer names and
the same parent trace. The script reopens both cut experiments. Add
`--recheck` to require an exact replay of the saved comparison.

```sh
python3 -B scripts/timing_spillover.py --before "$run-bypass" \
  --after "$run-resized-bypass" --tag "$run-paired"
python3 -B scripts/timing_mixed.py --cut "$run-bypass" --tag "$run-mixed" --six
```

The first mixed repair uses the complete set of measured networks
for the resized design. A failed screen has no admissible routing
request. The route worker reopens the mixed experiment, checks the
entire list and reserves the closest sites before running the router.

```sh
python3 -B scripts/timing_shield.py --mixed "$run-mixed" --tag "$run-leaves" --bus
python3 -B scripts/timing_detour.py --attempt "$run" --shield "$run-leaves" \
  --timing "$timing" --deps "$deps" --guide-um 100 --bank-sites --tag "$run-shield"
```

If a private branch fails the antenna check, repeat the protection
step on its own layout, with a fresh name. Repeat extraction and
all following analyses on the protected result. Run the shield
screen with `--analyze --bus` on its new mixed result. The
calibration command accepts a single directly verified protection
pass between the data delay edit and that second measurement.

```sh
python3 -B scripts/timing_calibration.py --before "$run-leaves" \
  --after "$run-protected-leaves" --tag "$run-calibration"
```

To include the second set of resistance tables in the graph
sensitivity test, use the matching `timing_resistance.py` result
as both the attempt and the review. The additional transitions
must come from that extraction. The new check keeps the original
host profile, 6 fF receiver loads, 5% parent variation and ±100 ps
launch error. Supply the original baseline interface under
`$run-interface`, and the matched primary mixed result under
`$run-mixed`. All six inputs must have the same clock and data
vertices. MAX is a repeated control and must produce identical
graphs. The two MIN and two TYP networks can differ.

```sh
python3 -B scripts/timing_transitions.py --deps "$deps" \
  --attempt "$run-itf" --review "$run-itf" --tag "$run-itf-arcs"
python3 -B scripts/timing_graph.py --attempt "$run-itf" --review "$run-itf" \
  --transitions "$run-itf-arcs" --audit --worst 3 --tag "$run-itf-graph"
python3 -B scripts/timing_networks.py --mixed "$run-mixed" --interface "$run-interface" \
  --resistance "$run-itf" --graph "$run-itf-graph" --transitions "$run-itf-arcs" \
  --trial "$trial" --tag "$run-networks"
```

For the widened experiment, use the same resized starting layout
and select a fresh destination for the new set of delays.

```sh
python3 -B scripts/timing_shield.py --mixed "$run-mixed" --networks "$run-networks" \
  --trial "$trial" --bus --tag "$run-wide"
python3 -B scripts/timing_detour.py --attempt "$run" --shield "$run-wide" \
  --timing "$timing" --deps "$deps" --trial "$trial" --guide-um 100 \
  --bank-sites --tag "$run-widened"
```

For the guarded derivative start from the resized chip
(`drive-01` in this run) with both resistance tables. The
[site bound](#the-failed-3-ps-placement-gives-a-tighter-bound)
is specific to this DEF. Use fresh tags, the same 100 µm guide
limit and the 2,166 fs guard increment. Inspect the first route
for antenna markers before the protection pass. The particular
antenna failure and diode belong to the recorded run. Recheck
all paths on the protected route.

```sh
python3 -B scripts/timing_shield.py --mixed "$run-mixed" --networks "$run-networks" \
  --trial "$trial" --bus --row --extra-fs 2166 --tag "$run-guard"
python3 -B scripts/timing_detour.py --attempt "$run" --shield "$run-guard" \
  --timing "$timing" --deps "$deps" --trial "$trial" --guide-um 100 \
  --bank-sites --tag "$run-guarded"
python3 -B scripts/timing_detour.py --attempt "$run-guarded" --protect \
  --timing "$timing" --deps "$deps" --guide-um 100 --tag "$run-guarded-protected"
```

The [comparison](../../scripts/timing_networks.py) checks the
new complete 5% networks against 27 direct timer cases, including
two earlier input profiles. For both 5% and 6%, the enlarged
envelope must be at least as adverse as the previous one and
each complete alternate at every timing class and endpoint.
Fixed arc intervals model a deliberate stress. Even a failure
does not show that a single extraction could realize the path.

Two extra reversed raw wire pairs on `itf-drive-01` also
occurred on `itf-aperture-01`. They exceed the tiny numerical
hull allowed for the primary export. The slow MIN rising wire
from `pw_output_3_1/X` into `uio_out[0]` reads 0.824539
and 0.793659 ps. Slow TYP rising from `pw_delay_5232/X`
into `engine.frontend._1594_/D` reads 1.710470 and 1.697698 ps.
Both are final D3 wires. Their nominal directional delay
differences are 30.880 and 12.772 fs. These observations alone
do not establish why the timer printed the pairs in that order.

Only on the alternate input, accept a crossed directional
pair beyond the original tiny-wire rule if both values are
positive, it is a final D3 interconnect into a measured capture
pin or matching output, and multiplying the early and late
values by 0.95 and 1.05 already orders the interval. Keep both
values under `directional_terminal_wires` and check that audit
on reconstruction. The intact replay preserves the two timer
directions. Before combining extractions, use the lesser raw
value for the early side and the greater for late, then apply
the corresponding derates. That widens the first interval by
29.336 fs early and 32.424 fs late at 5%. It cannot improve
a reported worst case. The ordinary adapter continues to reject
both nontrivial reversals.

## Timing input staging

The [host benchmark](../../scripts/benchmark-timing-staging.py) prepares
guard-03 inputs without launching a worker. See the [run instructions](../validation.md#check-timing-input-staging).
The primary case stages the 36-case extraction comparison, then selects
the 18-case derivative and its netlist. The arc export selects nine stock
tasks and changes the probe. The third case copies the top-level inputs
through the interface helper with the original plan as a control.

The [shared copier](../../scripts/timing_staging.py) creates a new file
exclusively, checks for a separate inode and verifies the exact SHA-256
from the plan or receipt. It rejects a changed source. SPEFs use Darwin
`clonefile` or Linux `FICLONE` when available. An unsupported operation or
cross-volume copy uses independent bytes. Darwin clones get data-file
permissions from the fresh sandbox. A failed staging directory may
contain partial inputs and must never be reused. Keep generated probes,
constraints and netlist overrides local to the new attempt.

The primary worker plan now retains the verified receipt digests. It
previously read all staged files again and adopted their then-current
hashes. The native worker still checks every input under the read-only
mount before running, and host replay still checks the saved plan and
files. The load probe binds each renamed `alt-*.spef` to its resistance
extraction receipt. Date and version normalization is only for comparing
extractions.

### Measurements on December 29, 2026 UTC

These are medians of three sequential runs per path on one APFS volume
with Python 3.13.5 and Darwin 25.6. Preparation includes staging checks.
The last column times a separate host recheck of the plan and local files.
Cache state and other host activity were uncontrolled. No CAD execution
time is included.

| Path | Before (ms) | Shared copier (ms) | Final (ms) | Recheck before → final (ms) |
| --- | ---: | ---: | ---: | ---: |
| Primary | 353.2 | 299.9 | 163.9 | 142.5 → 142.5 |
| Arc export | 206.4 | 158.0 | 158.4 | 140.7 → 138.1 |
| Interface helper | 186.2 | 156.6 | 160.0 | 140.0 → 137.9 |

Each path staged the same six distinct SPEFs, 330,540,913 logical bytes
per directory. The first two paths each went from 330,555,392 private
SPEF bytes to zero. The interface helper already cloned them. The three
archived controls account for 159,045,547 bytes. No remaining derivative
task selects them, but the pinned plan and worker still verify them.
Removing those bindings would require a separate plan change.

Darwin `ATTR_CMNEXT_PRIVATESIZE` measures bytes a file would free on
removal while its sources and snapshots remain. In a separate primary
control with all six clones disabled, the completed directory had
344,752,128 private bytes. With clones it had 14,196,736. Both had
344,709,091 logical bytes and 344,752,128 bytes by summed `st_blocks`.
Sampling immediately before each plan replacement and at completion
gave a peak of 344,750,137 logical and 14,241,792 private bytes with
clones. These file sums exclude directory metadata and system-wide
effects. They cannot predict campaign-wide SSD savings. Each temporary
tree was released after verification. Only small local reports remain.

The 18 original STA logs and both 72-case return-load sweeps had 162
different exact hashes. Independent in-memory gzip streams reduced
563,790,210 bytes to 67,318,478 at level 1 or 55,872,830 at level 6.
Reading, verifying, compressing, decompressing and matching the original
digests took 2.03 and 4.31 seconds respectively. No compressed files
were kept. This sample supports testing lossless compression for completed
logs before adding a shared store. It says little about other log types.

### Evidence and limits

All four revisions reproduced primary plan `ee242ecc…` and arc plan
`ef5a2235…`. The latter is the pre-change staging result. Independent
readback matched the original guard-03 route, 18-case matrix `b003ecab…`,
checks `f2b24c1c…` and nine SDFs. The December submission's 72-, 36-
and 18-case plans also matched their receipts. All 15 staged SPEF modes
matched the original sandbox modes in the final run. Reopening the archived
timing, current extraction and shift evidence reproduced the failing
request and CRC fall slacks of −33.390 and −1.745 ps.

The portable timing suite passed, including the Lean proofs and negative
controls. After the last permission change, the 236 Python timing tests,
141 portable submission tests and portable guard per-pin replay passed.
The forced ordinary-copy control ran on the Mac. Linux ioctl failure
was simulated. Native Linux cloning and a new container run remain untested.

The full per-pin replay still needs the original entry, readiness tree
and exact dependencies of all 40 reports. At inspection 21 report paths
were absent locally, including the arc export and resistance study.
The regenerated plans do not replace those observations. No historical
artifacts were migrated, no external archive was opened, and no new
physical measurement or qualification follows from staging.

Local `build/lean-timing/<tag>/report.json` receipts follow. Preserve
these measurements and the original inputs separately from the rebuildable
Lean cache. The first two revisions use the original benchmark format.

| Tag | Scope | SHA-256 |
| --- | --- | --- |
| `staging-baseline-01` | Before, `9d90e39f` | `85503b05bd3e7fb9b23938f374d3e0153c5dabcb11a2e3269d30c2a4c33008fe` |
| `staging-clone-01` | Shared copier, `08e765d5` | `b20a898a69aed70f3ecb16335b162d423611f004263f0ed0cf90f60ff9fc1319` |
| `staging-verify-01` | Reuse verified digests, `f5534462` with `--loads` | `57aacb100d773622d7e954988320ed8d901117b20d0b4cfda217c8b131d943f3` |
| `staging-final-01` | Final permissions, `a535660d` with `--loads` | `efd6fb0642bf581b0f79e93169e1a34a4c76e1bfb50adec2840f57045a6b0066` |
| `staging-modes-01` | December submission plans and SPEF modes | `fe0cd6371ea33a8f4cbe840dd7b1d478f30eabc27a2b24ac060436872fb7db3d` |
| `staging-copy-01` | Primary with the Darwin clone helper returning false | `49b347c625a4f146a8c2898f772fc901a692e3cc583526c008c5976a32595bcb` |
| `staging-peak-01` | Primary snapshots around plan replacement | `7d00f3081a4cdb7aecd54127f4a549e3cbabc139cb10d198e8c6b440fc541feb` |
| `staging-crosscheck-01` and `-02` | Saved evidence before and after removing the second hash pass | `d1000171521885fa9be06534cb27ae945bf3a795a573ffaff8767ba4930858bf` |

## Compressed timing recovery

On December 29, 2026 UTC we tested whether a future reader could
reassess the 18-case guard-03 measurement after losing the original
workspace. Use the [opt-in timing packer](../../tools/pinwheel-evidence-pack/README.md#recover-a-reviewed-timing-measurement)
for this scope. The experiment supports compressing completed evidence
while keeping active inputs on the same clone-capable volume. A shared
object store would add coordination and retirement rules. We have no
measurement yet of how much **additional** space sharing across independent
compressed packs would save.

### Scope of the recovered evidence

The [selection](../../tools/pinwheel-evidence-pack/guard-03.json) pins
the review from `replay-pins-guard-03` and the measured `timing/inputs.json`.
The resolver follows the route, extraction, worker plans, logs, SDFs,
review files, three reference views and three frozen authority files.
Ten more hashes were first recorded during collection preparation.
They cover the placement database, guide, detours, two route reports,
three container logs and the extraction and timing execution records.
These pins identify the bytes available on December 29. They add no
earlier provenance. All 95 paths including the selection have exact
SHA-256 identities. Historical absolute paths inside those bytes survive.
The restore procedure uses relative destinations only.

### Storage and time

| Sample | Files | Logical bytes | Summed block bytes | APFS private bytes |
| --- | ---: | ---: | ---: | ---: |
| Selected paths | 95 | 1,142,857,916 | — | — |
| Distinct raw contents | 87 | 916,196,597 | — | — |
| Local pack including seal | 88 | 193,276,671 | 195,829,760 | 194,871,296 |
| Temporary restore including seal | 96 | 1,142,886,020 | 1,143,111,680 | 800,104,448 |

Within this selection, exact deduplication removed 19.8% of logical bytes.
Gzip level 6 reduced the remaining 916,196,597 bytes to 193,248,567.
Including the 28,104-byte seal, the pack is 83.1% smaller than the
selected files. Nine SPEF paths account for six contents and 94,310,287
compressed bytes. All 24 logs were distinct. Their 62,620,811 bytes
compressed to 6,222,429. Nine distinct SDFs went from 248,153,250 to
46,983,258 bytes.

The largest observed combined payload was 1,336,162,691 logical bytes
with the pack and one restore present. Objects streamed directly to
their destinations. This sample excludes the pre-existing inputs, source
export, small reports and filesystem metadata. It is not a system-wide
peak. The restored SPEFs shared extents within the restore. Summed block
counts can count those extents twice and per-file private counts can omit
them entirely. The run added a local pack and receipts. It reclaimed no
space from the original evidence.

| Host operation (seconds) | `df4f6a46` | `4d0c08ba` |
| --- | ---: | ---: |
| Metadata plan | 0.231 | — |
| Collect, recheck and read back | 29.731 | — |
| Verify pack | 1.201 | 1.118 |
| Restore including verification | 3.118 | 2.721 |
| Recheck restored measurement | 12.490 | 11.959 |

Both drills used the same pack on the same Mac. Each timing is one wall
clock observation with uncontrolled cache state. The second checker added
stricter metadata checks and diagnostics. Differences in time do not
establish a speedup.

### Recovery test and limits

Each drill used a fresh export of the tracked `scripts/` and
`tools/pinwheel-evidence-pack/` directories. Separate Python processes
ran with `-I -S -B`. An audit hook rejected opens and directory listings
outside the export, Python and system paths and the inputs for each step.
It also rejected subprocesses and network connections. Deliberate reads
of the original measurement failed throughout, and reads of the pack
failed during replay. This checks Python dependencies on one host. It
does not establish OS isolation or independent recovery after machine loss.

All 95 restored hashes matched and the 96 files including the seal had
distinct inodes. Withholding the restored
`stock-MIN-nom_fast_1p32V_m40C.log` made replay fail. Both complete runs
repeated the existing route and timing checks, verified the nine SDF
identities, rechecked the screen choices and recovered matrix
`b003ecabf6d086ad6d2960fc560542b78191c1ee4ce13dfab21cc923b9b9eca5`.
Each scenario covered 6,051 endpoints at nine corners. Stock hold and
setup were +27.178 and +209.649 ps. Frozen hold and setup were +90.726
and +936.399 ps. Both had zero failing hold or setup endpoints.

This rechecks the saved measurement. It preserves the repair effects
report without rederiving the changes against every parent. No new route,
extraction, STA or Lean run occurred in these drills. The pinned runtime
and Nix dependencies remain external. The [full per-pin replay](#reopen-a-complete-chip)
still needs the GDS, complete entry and readiness evidence and the
dependencies of all 40 reports. No qualification or tapeout decision changed.

### Local recovery receipts

Keep the private pack and small receipts under
`build/lean-timing/archive-guard-01/` in this worktree. They are outside
Git. Only the disposable exports and temporary restores were released.
The table supplies the independent seal pin for this pack.

| File | SHA-256 |
| --- | --- |
| `plan.json` | `60a2a6459252fd3e407dd72482bde72eecb1ddd44a8a836e21f4b3926ab249e2` |
| `collect.json` | `8b14ae2435c37ab79f368b70475eea6aca076fd369f6824b7abf04ca33232698` |
| `collection-stats.json` | `2c93c469346a8f4a13795ca7e5778864afd4adb9978f8012d3ff386c2ee79024` |
| `archive/seal.json` | `bf0a5b0483564dd615627a20c272d480477933309d225d35c59da88e629828e3` |
| `offline-01/report.json` | `4fdaff36d76f85345329d727d8769c73bb9fafd0b21660320126e96661119674` |
| `offline-02/report.json` | `a1aa6c6455676f4b40951e6ec742dcc804cec66fdb114b449c2e4f70ace7a08b` |

Keep all originals protected. No external volume was used. Before relying
on an external copy, record its locator and pin separately and perform the
same check on another host. Before considering retirement, trace active
and retained references through parents, failures and counterexamples.
Hold anything outside the tested recovery scope. Retirement still needs
explicit authorization.

## Local receipts

The following paths are relative to `build/lean-timing/` and are ignored
by Git. Retain the input bundle and local PDK as well as the ODB, DEF,
netlist, logs, SPEFs and SDFs used by any promoted measurement.

### Reopen a complete chip

The [replay command](../../scripts/timing_replay.py) first checks the
portable loaded windows and their deliberate boundary crossings. With
the following local arguments it reopens the prior reports, including
the score, original timer logs, exported views, exact GDS, launch
samples, direct and mixed cases, and both adjacent basis points
of each crossing. It also checks the logic replay and select lead
of 2,282 cycles. The SHA-256 references below identify the resulting
`report.json` in each folder. The input reports themselves are bound
inside those receipts.

| Replay | Source reports | Loaded challenges | Receipt SHA-256 |
| --- | ---: | ---: | --- |
| `replay-skew-02` | 36 | 7 | `60045c9afca662f650357a0933051683f270ffa36337e1f0da727f7efcc5030e` |
| `replay-guard-03` | 36 | 7 | `40a70916eb4c728ce107b751f65a52baf62643300606dcf72199cbce451d5590` |
| `replay-pins-guard-03` | 40 | 11 | `39db43bd20ede9fb04b8cb60da18c0c1138687a353adb624e12cb1f3f4c0a373` |

The larger replay kept all 36 earlier source hashes and reproduced
the seven measured results. It added the four independent input
tests. All eleven predicted worst holds matched at the timer's
reported fs precision. Four are negative controls, including the
positive hold below reserve. Each chip reproduced the same joint
decisions at zero and +250 ps offset. This step reads the evidence
and recalculates the checks. It does not rerun routing or recreate
the physical files. Allow about an hour for each full replay here.

```sh
python3 -B scripts/timing_replay.py --chip guard --per-pin \
  --entry build/submission/entry-20261226-01 \
  --readiness build/readiness/20261226 \
  --tag replay-pins-guard-03 --recheck
```

For the 36-report comparisons omit `--per-pin` and use
`--chip guard --tag replay-guard-03` or
`--chip skew --tag replay-skew-02`. To write an independent
receipt under `build/lean-timing`, omit `--recheck` and supply
a fresh tag. Keep the GDS-specific inputs and the original
entry and readiness trees available. For just the portable
projection omit `--entry`, `--readiness`, `--tag` and `--recheck`.
That mode uses the tracked tables and cannot authenticate the
original physical run.

### Recheck the absolute arrivals and ideal clock experiment

The `arrivals-guard-03` report has SHA-256
`8aa419f0b9ce7411bf06e33b9240dad98db4280581bfbaad852322d1bafc6db7`.
It reopens the measured log and constraint pairs. Raising the
4 ns input maximum on one channel by 1 fs and lowering a limiting
early arrival by 1 fs both failed as intended. The initial rejection
test on the short, deliberately invalid kernel input exhausted the
smaller diagnostic depth. The generator now uses the existing
16,384 depth even when no raw pad controls are present. Both invalid
reductions now fail with the expected false-proposition diagnostic.

The [clock experiment](#how-much-could-clock-changes-buy) report
`leaves-guard-03/report.json` has SHA-256
`bd5d86d8080086a28ce8f2a7f68af0820b111978c3a0e56a964f10408ab73f88`.
Retain `pass-1.json` through `pass-6.json`, `leaves.tsv`, the
generated proof, logs and original graph inputs. Both experiments
require the 40-report replay above. The graph replay needs the
matching native executables. Reproduce the recorded results with
the pinned toolchain on the measurement machine.

```sh
python3 -B scripts/timing_arrivals.py --tag arrivals-guard-03 --trial "$trial" --recheck
python3 -B scripts/timing_skew.py --tag leaves-guard-03 --recheck
```

### Earlier measurements and controls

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
- `bulk-02`, `bulk-review-02`, `bulk-logic-02` and `bulk-ant-02` bind the
  29 min 59 s route, timing and logic results and diagnostic antenna report.
  `trace-bulk-01/stock-MAX-nom_slow_1p08V_125C/paths.json` contains the
  critical path sums.
- `wire-01`, `wire-review-01`, `wire-logic-01` and `wire-score-01` bind
  the 22 min 7 s reroute and the remaining failures.
- `compact-01`, `compact-review-01`, `compact-logic-01` and
  `trace-compact-01` bind the 15 ps experiment. The trace used the SDF
  alone for diagnosis and retains the differences from the timer.
- `host-ref-01`, `host-compact-01` and `compact-score-01` contain
  the direct boundary stress runs and the failed assessment.
- `channel-01`, `channel-review-01`, `channel-logic-01` and
  `host-channel-01` record the reroute and input delays.
- `protect-01`, `protect-review-01` and `protect-logic-01` bind
  the diode placement, route, timing observations and equivalence.
  `host-protect-01` contains the additional 18 early-input cases.
- `views-protect-01` and `enclosure-protect-02` bind the GDS and
  all 11 supplemental rules with no findings. The earlier
  `enclosure-protect-01/container.log` records a Docker mount error
  before checking. The retry mounted the GDS outside the export
  directory and read the same deck from the read-only inputs.
- `grid-protect-01` records a successful geometric check of the
  supply and return on the reopened ODB, with 200,052 internal rail
  terminals and two boundary terminals. This covers connectivity only.
- `layout-protect-01` reports zero items in the 23 antenna categories.
  The strict transistor LVS matched all 40 circuit pairs against the
  exported reference CDL.
- `precheck-protect-01` ran the ten pinned Tiny Tapeout checks on
  the re-exported GDS, abstract LEF and logical Verilog. All passed
  locally. The main deck had 332 categories, the pin-label check had
  21 and neither reported any markers. The zero-area report was empty.
- `budget-ref-03`, `proof-ref-02` and `proof-ref-stock-02` bind the
  corrected reference graph from `cert-frozen-04` and the two reference
  bounds. `budget-protect-01`, `proof-protect-02` and `limit-protect-01`
  bind the protected graph, checked theorem and 18 direct boundary tests.
  The first proof tags also emitted a secondary error from a dependent
  theorem on the rejected control. The retry isolates the false premise.
- `arcs-protect-01` and `cert-protect-01` preserve the transitions,
  graph, numerical comparisons and the critical witnesses in each
  stock corner's `paths.json`.
- `derate-protect-01` preserves every endpoint prediction and the
  reduced class tables at 5%, 6%, 7% and 8%. `rate-protect-01`
  contains the two kernel proofs and their negative controls.
- `dcheck-protect-01` binds 36 direct OpenSTA runs to that saved
  prediction. `pads-protect-01` binds the 45-case launch pilot to
  the December parent archive. `pilot-ingress-01` and
  `pilot-output-01` are preliminary translations from that pilot.
- `reserve-25-itf`, `reserve-27-itf` and `reserve-30-itf` preserve
  the 72-case private-buffer screens. `margin-01`, `margin-logic-01`
  and `margin-review-01` retain the 42-buffer experiment.
  `feedback-25-01` is its follow-up screen.
- `margin-02`, `margin-review-02`, `margin-logic-02` and
  `host-margin-02` cover the 43-buffer route and direct tests.
  `arcs-margin-02`, `cert-margin-02`, `budget-margin-02` and
  `proof-margin-02` bind the traces, table and clock proof.
- `itf-margin-02` contains the alternate 36 measurements.
  `derate-margin-02` and `rate-margin-02` preserve the fixed-arc
  predictions and the two checked crossing limits.
  `dcheck-margin-02` contains the four nine-corner challenges.
- `output-protect-01` records both baseline zero-minimum output
  challenges. `reset-margin-01` records the 18 schematic trials.
- `limit-margin-02` records the adjacent uncertainty cases.
  `pads-margin-02` preserves all 72 projected measurements and
  `launch-proof-margin-02` the 324 rows, proof and negative control.
  `ingress-margin-02` and `ingress-split-02` preserve the two
  input-only rejections, `ingress-leaves-02` the combined selection.
- `launch-01`, `launch-logic-01`, `launch-review-01` and
  `host-launch-01` bind the combined input and register experiment
  to the timing, functional and interface results.
  `arcs-launch-01`, `cert-launch-01`, `budget-launch-01`,
  `proof-launch-01`, `derate-launch-01` and `rate-launch-01`
  record the measured arcs and the native and kernel results.
- `pads-launch-01` binds the eight nine-corner pad experiments to the
  same December archive. `feedback-launch-01` compares the 36
  stressed zero-offset cases against `ingress-leaves-02`.
  `output-launch-01` records the failures at the tighter output
  minimum and the resulting depth selection.
- `views-margin-02`, `enclosure-margin-02` and
  `grid-margin-02` hold the earlier route's export, eleven additional
  enclosure checks and rail checks on 200,188 internal terminals.
- `return-01`, `return-logic-01`, `return-review-01`,
  `host-return-01` and `select-return-01` hold the first output
  bank, timing, original and revised demonstrations. `select-probe-01`
  tested the three additional arrival probes on the reduced problem.
- `arcs-return-01`, `cert-return-01` and `cert-return-02`
  record the raw arc exports, rejection and conservative replay.
  `budget-return-01`, `proof-return-01`, `limit-return-01`,
  `derate-return-01` and `rate-return-01` preserve the two
  fixed-arc experiments, the clock challenge and the kernel proofs.
- `itf-return-01`, `pads-return-01` and `launch-proof-return-01`
  bind the additional resistance and launch measurements and
  the common input interval. `views-return-01`, `enclosure-return-01`,
  `grid-return-01` and `layout-return-01` retain the layout,
  supplemental checks, rail connectivity, LVS and antenna results.
- `ingress-jitter-01` and `ingress-jitter-02` contain the
  110 ps early shift screens without and with D3 at the leaves,
  respectively. `jitter-01`,
  `jitter-logic-01`, `jitter-review-01` and `host-jitter-01`
  bind the route, equivalence and primary interface cases.
  `arcs-jitter-01`, `cert-jitter-01`, `budget-jitter-01` and
  `proof-jitter-01` contain the detailed replay and clock proof.
- `pads-jitter-01`, `feedback-jitter-01` and `output-jitter-01`
  hold the pad projections, comparison with the 150-leaf plan,
  negative zero-output results and new bank selection.
- `output-return-01` holds all three nine-corner zero-output
  minimum challenges on the earlier output repair.
- `aperture-01`, `aperture-logic-01`, `aperture-review-01`,
  `host-aperture-01` and `select-aperture-01` contain the route,
  register and output logic, both demonstrations and timing.
- `arcs-aperture-01`, `cert-aperture-01`, `budget-aperture-01`,
  `proof-aperture-01`, `derate-aperture-01` and `rate-aperture-01`
  bind the raw delays, six wire intervals, traversals, clock queries,
  derate predictions and corresponding kernel checks.
- `views-aperture-01`, `grid-aperture-01` and `enclosure-aperture-01`
  bind the second bank streamout, geometric connectivity and enclosure checks.
- `itf-aperture-01`, `pads-aperture-01` and `launch-proof-aperture-01`
  retain the alternate extraction, eight interface profiles and
  proof of the input interval on the second output bank.
  `output-aperture-01` contains the zero-minimum response.
- `cut-return-01` binds both original graphs and marked graph
  identities to the 252 class rows and the four checked intervals.
  The original class tables came from `derate-return-01`. The
  complete graph replay reproduced the rejection.
- `cut-aperture-01` contains the 252 rows, graph identities,
  four checked ranges and negative controls for the admitted trial.
- `drive-01`, `drive-review-01`, `drive-logic-01`,
  `select-drive-01` and `host-drive-01` contain the resized route,
  both logic demonstrations and the first 36 timing cases.
  `arcs-drive-01`, `cert-drive-01`, `budget-drive-01`,
  `proof-drive-01`, `derate-drive-01` and `rate-drive-01` contain
  the physical transfer data, native checks and clock and rate proofs.
  `cut-drive-01` repeats the marked experiment on the new graph.
- `itf-drive-01` passed the second resistance extraction with
  +25.203 ps hold and +312.420 ps setup under the stock constraints.
  `pads-drive-01` and `launch-proof-drive-01` include the two pad
  drivers and the kernel proof over their input limits. The raw
  interval is [−146.895, 2,535.400] ps relative to the host clock,
  limited by reset and `ui_in[5]`. It contracts to [−21.895,
  2,435.400] ps with 100 ps error and 25 ps hold reserve.
- `arcs-itf-drive-01`, `cert-itf-drive-01` and `networks-drive-01`
  include all nine alternate transition graphs, exhaustive replay
  and the enlarged sensitivity calculation. The class bounds are
  tracked in `drive-networks.tsv`.
- `paired-drive-01` contains the matched edge counts, graph hashes
  and potentials. The 504 class bounds are tracked and replayed
  against the original and resized cut tables.
- `views-drive-01`, `grid-drive-01` and `enclosure-drive-01` retain
  the geometric checks. GDS SHA-256
  `77c939aea82567b8273e64cf80e8c5347cb6eb35d94574f49cc6ad4cc321ea93`.
- `mixed-aperture-01` contains per-endpoint minima for both rates,
  the combined graph hashes and the class comparison with the
  three intact wire networks. The smaller class table is tracked.
- `mixed-drive-01` records the two mixed rates after the resize.
  The portable replay checks all intact references against the
  original graph classes before checking the mixed limits.
- `leaves-aperture-01` is the rejection with 12 unavailable choices.
  `joint-aperture-01` repeated that control and evaluated the two
  bus prices. Ten setup failures remained. The kernel checked an
  extra reserve limit of −98.948 ps, including for ideal nonnegative
  delays. The mixed 5% setup minimum of −97.948 ps is charged a 1 ps
  target. No additional D delay can recover this deficit.
- `joint-drive-01` verifies 21 observations per endpoint. Its
  `general/` subdirectory preserves the two standard price
  rejections. The 42 limited edits require new physical evidence.
- `shield-01/route/container.log` preserves the first rejected
  placement. Omit `--bank-sites` to reproduce the distance check
  on spare fillers alone.
- `shield-02/route/edits.json` records all four sites above and
  the four new reset branches. The largest new reset distance is
  30.199 µm. The two D1 distances are 113.637 and 117.477 µm.
  The longest ordinary placement is 193.983 µm.
  It took 1,163 seconds to get zero routing markers. The wire
  records for `clknet_7_18__leaf_clk` and `clknet_leaf_728_clk`
  changed without moving clock cells or changing connectivity.
  The Metal3 cumulative area ratio at
  `engine.frontend._1424_/D` was 223.94 against 200 on the new
  171.358 µm placement. The failing net `pw_delayed_5381`
  and pin are retained in `shield-02/route/after.rpt`. Use
  the timing of this layout only to diagnose the change.
  `shield-review-02` found +25.212 ps hold and +304.977 ps
  setup on stock timing. All 42 new delays fit their assumed net
  changes across the 18 cases. The two short direct NOR branches
  cost at most 147.230 and 144.062 ps of setup. The previously
  buffered branch into `_1100_` gained at least 43.958 ps of hold
  and cost at most 152.312 ps of setup at 8.037 µm.
- `shield-03` added one diode, `pw_ant_3`, on that private branch
  at 12.782 µm from the capture pin. The 747 s route finished
  with no markers or antenna violations. Eight prior signal routes
  changed, including `clknet_7_36__leaf_clk` and `clknet_leaf_98_clk`.
  `shield-review-03` measured +25.212 ps hold and +308.480 ps setup
  at stock settings. `shield-logic-03` covers all 6,039 registers
  and 24 outputs, and `select-shield-03` reproduced the ordering.
  `views-shield-03` contains 100,605 instances. Exported GDS SHA-256
  `355cbcea08bfc71f6b21d7e683c05bc50d03919773b759107698111c299ba033`.
  Its SHA-256 after timestamp normalization is
  `7588da110b15dceb63f67e0e0ae021c2a7e5fa9c782ee8d0ed194856b13aaff4`.
  `enclosure-shield-03` passed 11 checks and `grid-shield-03`
  found both rails connected.

- `cert-shield-03`, `budget-shield-03` and `proof-shield-03`
  cover the protected route. Across the three stock, early and
  edge profiles all signs agreed. The largest hold difference
  was 1.718 fs rounded up and the largest setup difference was
  14.500 fs rounded up. The exact clock limits on the edge profile
  are U + G ≤ 275.21236765 ps and P − U − G ≥ 19,441.52393325 ps.
  Fifteen local queries took 5.265–11.078 ms, median 6.498 ms.
- `derate-shield-03`, `rate-shield-03`, `cut-shield-03`,
  `mixed-shield-03`, `phase-shield-03` and `joint-shield-03`
  retain the sweep, bypass, opposing paths and joint assessment.
  `calibration-shield-03` compares the 882 measured sample pairs
  with `joint-drive-01`. `itf-shield-03` gives +25.203 ps and
  +308.480 ps on the direct stock checks.

- `arcs-itf-shield-03`, `cert-itf-shield-03` and
  `networks-shield-03` cover the alternate and both mixed
  models. The 27 alternate direct cases have no sign changes.
  Nine setup differences exceed 10 fs, at most 12.223 fs.
  `wide-drive-01` retains all 39 adjusted measurements per pin,
  its rejected `general/` control and the 65 cell choices.
- `widen-01` routed in 825 s with zero markers. It preserved
  the five planned distances, with the extra nearby buffer at
  `engine.core._4962_/D` 15.243 µm away. The longest of the
  five new reset moves measures 30.735 µm. At
  `engine.frontend._1424_/D`, now on `pw_delayed_5399`, the
  same 223.94 versus 200 antenna failure returned. Do not
  use this intermediate route for timing acceptance.

- `wide-shield-03` is the failed second-stage control at bit 56.
  `widen-02` adds `pw_ant_3` to `pw_delayed_5399`, again
  12.782 µm from D. The 735 s pass changed eight existing
  routes including two clock routes. The 100,667-instance
  result has zero route markers and zero antenna findings.
  Routed ODB SHA-256
  `55ec3187bfe57e60e5d0ec7e0f83ef4f18e2a070290c67349c4b9f62ea19bf3f`.
  `widen-logic-02` passed on 6,039 registers and 24 outputs
  with the original public trace and all mismatch controls.

- `phase-drive-01` records both rising paths under all four wire
  assumptions, the leaf-pair survey, the kernel proof and the
  rejected one-unit change to the sum.
- `load-aperture-01` and `early-aperture-01` passed all 144
  receiver-load cases. The early-launch prediction missed by at
  most 1 fs. Hold and setup minima were +25.203 and +82.544 ps.
- `score-protect-01/report.json` with SHA-256
  `1ced5db4c4efd26147224786e6debbf4c561861f6d6b52939674b42f252a09c1`
  passed the full local assessment with no missing checks. Its scope
  is the 72-case engineering screen and the associated physical and
  functional checks. The deliberate boundary failures and additional
  pad projection are reported separately.
- `cert-frozen-02` and `budget-ref-01` preserve the unexpected
  zero-arrival discrepancy with `arcs-frozen-01`.
- `arcs-frozen-02`, `cert-frozen-03` and `budget-ref-02` record the
  broader export and the regression at `engine.frontend._0423_/D`.
- `arcs-frozen-01` and `cert-frozen-01` contain the detailed arc export
  and checked fast and exhaustive results. `views-ref-01` and
  `control-01` retain the GDS comparison.
