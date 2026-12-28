"""Render a short local decision record from a verified submission rehearsal."""
from streaming_8x4_tt_rehearsal import require
from submission_package import ASSET
from submission_precheck import TOP, view_hashes


def physical(diagnostics):
    if not diagnostics["requested"]:
        return ("Timing and power diagnostics were skipped for this attempt. "
                "Use the [physical study](../../../docs/research/status.md) for the open decisions.")
    power = diagnostics["power"]
    timing = diagnostics["timing"]
    rows = timing["scenarios"]
    labels = [
        ("frozen", "Provisional, 50 MHz"), ("slow_clock", "Provisional, 4 MHz"),
        ("uncertainty", "250 ps uncertainty, 50 MHz"), ("slow_uncertainty", "250 ps uncertainty, 4 MHz"),
        ("derate", "5% derating only"), ("stock", "Stock LibreLane constraints"),
        ("hold200", "Stock with 200 ps hold"), ("hold180", "Stock with 180 ps hold"),
    ]
    current = diagnostics["current"]["scenarios"]
    reply, shift = diagnostics["reply"], diagnostics["shift"]
    crc = shift["samples"]["crc"]["fall"]
    limits = shift["max_violations"]
    entries = [(name, rows[key]) for key, name in labels]
    entries.extend([("Current tools, provisional constraints", current["frozen"]),
                    ("Current tools, stock LibreLane constraints", current["stock"])])
    table = [f"| {name} | {row['setup_ns']:+.3f} | {1000 * row['hold_ns']:+.3f} | "
             f"{row['max_hold_violations']:,} |" for name, row in entries]
    return f"""[OpenSTA replay](timing/readback.json) reproduced {timing['matching_archive_logs']} archived corner logs.
The first eight rows use the archived tools and parasitics. The last two use
[new extraction](current/readback.json) and [current timing tools](current/timing/readback.json).
All rows use the same frozen layout and draft extraction. Each reports the worst slack and
the largest single-corner hold failure count across nine corners.

| Clock assumptions | Setup (ns) | Hold (ps) | Failing hold endpoints |
| --- | ---: | ---: | ---: |
{chr(10).join(table)}

A negative number is a timing failure under those assumptions. The two hold-only changes
are sensitivity tests. A slower clock does not repair a same-edge hold failure.
The actual parent clock budget and accepted extraction remain open.

[Reply controls](reply/report.json) blocked {reply['guarded_pairs']} direct mux paths in the settled
Boolean model. All {reply['observed_pairs']:,} negative launch and capture pairs remain in the timing results.
[Shift probes](shift/readback.json) observed {crc['still_selected']} falling CRC transitions with the path
selected on both sides of the edge. The stock hold margin for that direction reached
{shift['fall_ns']['crc']*1000:+.3f} ps. The falling request path reached {shift['fall_ns']['request']*1000:+.3f} ps,
but the select changed on the same edge. The functional replay cannot resolve that race.
Across 18 cases the largest violation counts for slew, capacitance and fanout were
{limits['max_slew']}, {limits['max_capacitance']} and {limits['max_fanout']} respectively.

[DC readback](power/readback.json) covered {power['cases']} archived workloads.
The largest combined drop at one cell was {power['max_drop_mv']:.3f} mV.
The peak current was {power['peak_ratio']:.2%} of the limit among covered widths.
There were {power['outside_table']:,} observations outside the width table.
No new power solve, transient analysis or electrical qualification was performed."""


def guard_physical(data):
    timing, power, reset, selector = (data[k] for k in ("timing", "power", "reset", "selector"))
    stock, host = timing["stock"], timing["host"]
    ps, counts = host["units_per_ps"], host["accepted"]
    cases, vias = power["cases"], power["vias"]
    peak = max(v["peak_ratio"] for v in cases.values())
    landing = max(m for v in cases.values() for m in v["landing_ma"].values())
    return f"""[Guard-03 engineering checks](guard-evidence.json) · [Raw receipt identities](guard-sources.json)
· [Host limits in integer fs](host-limits.tsv)

| Check on the packaged layout | Local result |
| --- | --- |
| Stock 20 ns constraints, {stock['cases']} draft extraction and library combinations | {stock['hold_fs']/1000:+.3f} ps hold and {stock['setup_fs']/1000:+.3f} ps setup across {stock['endpoints']:,} endpoints |
| Lean timing checks | {host['fixed_checks']} clock constraints, {host['arrival_checks']:,} input conditions. The proposed row retains {host['hold']/ps:.3f} ps hold and {host['setup']/ps:.3f} ps setup after reserves |
| Proposed shuttle wrapper | All {selector['codes']:,} selector codes checked. Example address {selector['address']} preserved {selector['others']} other placements and replayed the packaged demo and sensor |
| Reset | {reset['pins']:,} tied pins on {reset['networks']:,} nets, {reset['shared']} shared. Two extracted trees passed {reset['captures']} captures at three device corners |
| DC power | {cases['reset-upload-slot']['power_w']*1000:.3f} mW reset/upload and {cases['demo-slot']['power_w']*1000:.3f} mW demo. Worst modeled drop at one cell was {max(v['drop_mv'] for v in cases.values()):.3f} mV |
| Current and drawing checks | {peak:.2%} peak of the covered limits. Traced 92,291 out-of-table edges separately. Reviewed {vias['arrays']:,} arrays. Largest projected net landing bound {landing:.5f} mA |

### Before relying on silicon

- Obtain the assigned location, host clock, input arrivals including reset, driver slew, return loads and
  board timing. At ±100 ps launch error, {counts['0']['row']}/12 row samples and {counts['0']['all']}/52 overall
  fit at zero offset. A modeled +250 ps shift of data and reset covers {counts['250']['all']}/52.
  No offset has been applied to a board. Check the [host contract](../../../docs/submission.md#guard-03).
- Get the accepted extraction and rerun timing on the integrated parent. The independent-wire 6% stress
  still fails both hold and setup outside the checked operating model.
- Confirm shared tie usage, ramp and reset sequencing. The two transistor examples used a {reset['ramp_ns']} ns ramp,
  quiet neighbors and the first clock at {reset['first_edge_ns']} ns. The latest 90% crossing was
  {reset['settled90_ns']:.4f} ns. The public reset uses synchronous initialization.
- Check actual supply contacts and switch resistance, dynamic droop, temperature and individual conductor
  and contact currents. The DC sources were ideal. Drawn widths do not qualify local current density."""


def render(report):
    require(report["status"] == "local-pass" and report["phase"] == "complete"
            and report["custom_gds_eligibility"] == "unconfirmed"
            and not any(report[k] for k in ("hosted", "submitted", "board_exercised", "fabrication_qualified")),
            "A local review requires a complete rehearsal with no external claims")
    tag, design = report["tag"], report["design"]
    g = report["gates"]
    f, w, eq = g["foundation"], g["witness"], g["equivalence"]
    checks = g["precheck"]
    markers = sum(d["markers"] for d in checks["decks"].values())
    corpus = g["behavior"]["corpus"]
    geometry = g["package"]["readback"]["geometry"]
    warning = ("The Ethernet SNI experiment requires 60 MHz and stays outside the 50 MHz demo target."
               if g["chip"]["warnings"] else "The chip manifest reported no warnings.")
    layout = report.get("layout")
    comparison = ("LVS and antenna were skipped in this attempt." if layout is None else
                  f"[Transistor LVS and antenna](layout/readback.json) matched {layout['circuit_pairs']} "
                  f"circuit pairs and cleared {layout['antenna_categories']} antenna categories. The proof "
                  f"netlist and reference schematic agreed across {layout['connectivity']['instances']:,} instances.")
    return f"""# Pinwheel 8×4 · local review

**Local checks passed.** Hosted GDS and precheck, custom-GDS eligibility and filing remain open.
There is no board result or fabrication approval.

[Read the entry](../../../docs/jane-street-8x4-entry.md) · [Release instructions](../../../docs/submission.md#release-day) · [Full report](report.json)

| Reviewed item | Identity |
| --- | --- |
| Source commit | `{report['commit']}` |
| [Release input ZIP](package/{ASSET}) | `{g['package']['asset_sha256']}` |
| GDS of `{design}` | `{view_hashes(design)[TOP + '.gds']}` |
| Tiny Tapeout action | `{g['resources']['action']}` |

## What passed

- [Public tests](portable.log) ran {sum(g['portable'].values())} submission and host-interface checks without skips.
- [Foundation](../../validation/{tag}/report.json) ran {f['suites']} suites and audited {f['theorems']:,} theorems.
  [Witness](../../witness/{tag}/report.json) audited {w['theorems']:,} theorems separately. These counts overlap.
- [Regeneration](../../release-rtl/{tag}/report.json) matched {g['rtl']['files']} RTL files and passed {g['rtl']['simulations']} bring-up cases.
  {warning}
- [Equivalence](equivalence/report.json) covered {eq['states']:,} register transitions and {eq['outputs']} outputs,
  with initialization checked on both sides and {eq['rejected_controls']} deliberate errors caught.
- [Simulation](behavior/receipt.json) passed {corpus['positive_cases']} gate cases, detected the sampler change
  and checked {sum(g['boundaries'].values())} boundary cases. [Four uploads](demo/report.json) matched across
  {g['demo']['trace']['edges']:,} observed clock edges. The two sensor programs differ by one word.
  A second read returned the channel labels −32 and +128 through the same program.
  Both models also captured a delayed conversion while the host was idle for 50,000 core clocks.
- [Tiny Tapeout precheck](precheck/precheck.json) passed {checks['executed_checks']} local checks with {markers} layout markers.
  [Package readback](package/receipt.json) compared {geometry['cells']} cells, {geometry['layers']} layers
  and {geometry['labels']} labels after GDS to OASIS conversion.
- {comparison}

![Two runs of the same simulated sensor with different clock counts](demo/gain.svg)

## Physical limits

{guard_physical(g["engineering"]) if "engineering" in g else physical(report["diagnostics"])}

## Before filing

1. Confirm which flow qualifies. Keep any new standard-flow layout separate.
2. After review and approval, publish the reviewed revision and run the matching manual workflow.
3. Verify the hosted commit, run and artifacts before using the organizer form.

Recheck this local evidence at the same clean commit with
`python3 -B scripts/check-submission.py --tag {tag} --design {design} --verify`.
"""
