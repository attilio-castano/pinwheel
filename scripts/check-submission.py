"""Rehearse a pinned TTIHP27a entry from a clean commit. No publication or submission."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

from process_group import run_captured
import streaming_8x4_jane_street_behavior as behavior
from streaming_8x4_tt_rehearsal import digest, file_record, read_json, require
from streaming_tt_signoff import write
import submission_equivalence as equivalence
import submission_package as package
import submission_precheck as tt
import submission_review as review
from submission_waveform import waveform

ROOT = tt.ROOT
BUILD = ROOT / "build"
DEB = "klayout_0.30.12-1_ubuntu24.04_amd64.deb"
BOUNDARIES = {"host": 8, "serial": 6, "uart": 15, "i2c": 12}
BRINGUP = ["i2c_read", "i2c_write", "spi_duplex", "uart_rx"]
WORKFLOWS = (".github/workflows/ttihp27a.yml", ".github/workflows/ttihp27a-stock.yml")
SCHEMA = "pinwheel.local-submission.v4"
PORTABLE = ("test_submission_*.py", "test_streaming_ready_transport.py", "test_streaming_ready_wire_cases.py")


def portable_counts(counts):
    require(counts.keys() == set(PORTABLE) and all(type(n) is int and n > 0 for n in counts.values()),
            "Missing portable tests")
    return counts


def portable_tests():
    """Use the same public checks locally and in the hosted verifier."""
    from contextlib import redirect_stdout
    import unittest

    counts = {}
    with redirect_stdout(sys.stderr):
        for pattern in PORTABLE:
            tests = unittest.TestLoader().discover(str(ROOT / "test"), pattern=pattern)
            n = tests.countTestCases()
            result = unittest.TextTestRunner(verbosity=2).run(tests)
            require(result.wasSuccessful() and result.testsRun == n and not result.skipped,
                    f"Failed or skipped portable checks for {pattern}")
            counts[pattern] = n
    return portable_counts(counts)


def snapshot():
    def git(*args):
        return subprocess.check_output(["git", "--no-optional-locks", *args], cwd=ROOT, text=True).strip()

    commit = git("rev-parse", "HEAD")
    require(not git("status", "--porcelain", "--untracked-files=all"), "Use a clean source checkout")
    require(commit == git("rev-parse", "HEAD"), "Checkout changed during inspection")
    return commit


def check_tag(tag):
    require(re.fullmatch(r"[a-zA-Z0-9][a-zA-Z0-9_-]{0,63}", tag), "Use a plain fresh tag")


def destination(tag):
    check_tag(tag)
    require(BUILD.resolve() == BUILD, "Use a checkout with a local build directory")
    for name in ("submission", "release-rtl", "validation", "witness"):
        path = BUILD / name / tag
        require(path.resolve() == path and not os.path.lexists(path), f"Use a fresh output path: {path}")
    return BUILD / "submission" / tag


def verify_rtl(report, commit):
    require(report["passed"] is True and report["rtl_identical"] is True
            and report["source_commit"] == commit and report["worktree_clean"] is True
            and len(report["rtl"]) == len(package.RTL)
            and {r["file"]: r["generated"] for r in report["rtl"]} == package.RTL,
            "RTL does not match this source and the four frozen pins")
    modes = report["simulation"]["modes"]
    require(set(modes) == {"default", "fast", "standard"}
            and all(m["passed"] is True and m["cases"] == BRINGUP for m in modes.values()),
            "Incomplete bring-up tests")
    return dict(files=len(package.RTL), simulations=len(modes) * len(BRINGUP), circt=report["circt_version"])


def chip_summary(manifest, rows):
    require(rows and all(r["kind"] in ("ok", "note", "warning") for r in rows), "Pin or clock mismatch")
    warnings = [r for r in rows if r["kind"] == "warning"]
    require(len(warnings) <= 1 and all(
        (r["copy"], r["field"], r["actual"], r["expected"]) ==
        ("manifest program_clocks", "ethernet_sni_tx", 60_000_000, 50_000_000) for r in warnings),
        "Review a new chip contract warning before release")
    return dict(manifest_sha256=digest(manifest), rows=len(rows), warnings=warnings)


def verify_behavior(directory, design=tt.FROZEN):
    views = tt.view_hashes(design)
    report = read_json(directory / "receipt.json")
    require(report["passed"] is True and report["suite"] == "all"
            and report["design"] == design and report["netlist_sha256"] == views[tt.TOP + ".v"]
            and report["target_gds_sha256"] == views[tt.TOP + ".gds"]
            and report["pdk_revision"] == tt.CURRENT.pdk and report["model_sha256"] == behavior.PDK_MODELS,
            "Wrong gate simulation, PDK or model inputs")
    demo = report["succession"]["exact"]
    require(demo == report["succession"]["rtl"] and demo["trace"]["edges"] == 22323
            and demo["cold_resets"] == 1 and demo["warm_resets"] == 0 and demo["native_processes"] == 1
            and [case["case"] for case in demo["cases"]] == ["uart", "i2c_read", "spi", "jtag"],
            "Four-program succession failed")
    for model in ("exact", "rtl"):
        file_record(directory, model + "-succession.bin", demo["trace"]["sha256"])
    corpus = report["corpus"]
    require(corpus["positive_cases"] == 35 and corpus["negative_cases"] == 1
            and corpus["sampler_terminal_delta_edges"] == -1 and corpus["physical_edges"] == 513297,
            "Missing regression or negative control")
    positive = dict(behavior.HISTORICAL)
    positive.pop(behavior.MUTANT_TRACE)
    require(report["rtl_trace_replays"] == positive, "Missing RTL replay")
    for path, sha in behavior.HISTORICAL.items():
        file_record(directory, path, sha)
    return dict(corpus=corpus, rtl_replays=len(positive), demo=demo["trace"])


def boundary_count(mode, rows):
    if mode == "host":
        require(len(rows["stable"]) == 2 and len(rows["perturbations"]) == 6, "Missing host test")
        rows = rows["stable"] + rows["perturbations"]
    require(isinstance(rows, list) and len(rows) == BOUNDARIES[mode], "Incomplete " + mode + " suite")
    return len(rows)


def boundary_models(out, design):
    expected = {**tt.view_hashes(design), **behavior.PDK_MODELS}
    result = {}
    for mode in BOUNDARIES:
        directory = out / mode
        model = read_json(directory / "model.json")
        pins = model["inputs"]
        require(len(pins) == len(expected) and {Path(p).name: v for p, v in pins.items()} == expected
                and model["compile"]["exit_code"] == 0, "Wrong boundary model for " + mode)
        file_record(directory, "bridge.sv", model["bridge"]["sha256"])
        file_record(directory, "exact.vvp", model["compile"]["output"]["sha256"])
        result[mode] = digest(directory / "model.json")
    return result


def verify_demo(directory, design=tt.FROZEN):
    from streaming_ready_hx711 import check_following, check_paused

    report = read_json(directory / "report.json")
    runs = report["runs"]
    require(report["design"] == design and report["netlist_sha256"] == tt.view_hashes(design)[tt.TOP + ".v"]
            and report["complete"] is True and report["board_exercised"] is False and set(runs) == {"rtl", "gates"}
            and runs["rtl"]["result"] == runs["gates"]["result"]
            and runs["rtl"]["sensor"] == runs["gates"]["sensor"], "Incomplete public demo")
    sensor = runs["rtl"]["sensor"]
    check_paused(sensor["paused"])
    check_following(sensor["gain_pair"])
    expected = [("A128", -8388608, 25, False), ("B32", 8388607, 26, False),
                ("A64", -123456, 27, False), ("A128", 0, 25, True)]
    require([(r["next_conversion"], r["sample"], r["pulses"], r["ready_at_submit"])
             for r in sensor["conversions"]] == expected and sensor["wrong_gain_control_pulses"] == 26
            and sensor["absent_sensor_fault"] is True, "HX711 demonstration or control missing")
    trace = runs["rtl"]["result"]["trace"]
    for name in runs:
        file_record(directory, name + ".bin", trace["sha256"])
    require((directory / "gain.svg").read_bytes() == waveform(sensor["gain_pair"]).encode("utf-8")
            == (ROOT / "docs/images/hx711-gain.svg").read_bytes(), "Published gain waveform changed")
    return dict(report_sha256=digest(directory / "report.json"), trace=trace, sensor=sensor)


def lean_summary(name, path):
    receipt = read_json(path)
    require(receipt["audited_theorems"] > 0 and receipt["audited_declarations"] > 0, "Missing Lean audit")
    summary = dict(report_sha256=digest(path), theorems=receipt["audited_theorems"],
                   declarations=receipt["audited_declarations"])
    if name == "foundation":
        require(receipt["untrusted_axiom_rejected"] is True and receipt["executable_suites"] > 0,
                "Missing executable suites or axiom control")
        summary["suites"] = receipt["executable_suites"]
    return summary


def diagnostic_summary(name, directory):
    if name == "current":
        from submission_extract import verify_current
        return verify_current(directory)
    if name == "reply":
        from submission_reply_hold import verify
        return verify(directory.parent / "equivalence", directory.parent / "current/timing", directory)
    if name == "shift":
        from submission_shift_hold import verify
        return verify(directory, directory.parent / "current/timing", directory.parent / "behavior")
    path = directory / "readback.json"
    result = read_json(path)
    require(result["target_gds_sha256"] == tt.release.GDS, "Physical candidate mismatch")
    if name == "power":
        from submission_power import REPORTS
        require(result["schema"] == "pinwheel.submission-power.v1" and result["reports"] == REPORTS
                and len(result["cases"]) == 12 and all(result[k] is False for k in
                    ("solver_rerun", "transient_droop_analyzed", "qualified_ir_drop", "qualified_em")),
                "Unexpected power coverage or claim")
        cases = result["cases"]
        require(result["max_drop_mv"] == max(r["drop_mv"] for r in cases)
                and result["peak_ratio"] == max(r["peak_ratio"] for r in cases), "Power extrema changed")
        return dict(report_sha256=digest(path), cases=len(cases), max_drop_mv=result["max_drop_mv"],
                    peak_ratio=result["peak_ratio"], outside_table=sum(r["outside_table"] for r in cases),
                    solver_rerun=False)
    from submission_timing import AUTHORITY, BASE_SDC, CONFIG, SCENARIOS
    rows = result["scenarios"]
    require(name == "timing" and result["schema"] == "pinwheel.submission-sta.v1"
            and result["archive"] == AUTHORITY and result["matching_archive_logs"] == 9
            and result["stock_sdc_sha256"] == BASE_SDC and result["stock_pdk_config_sha256"] == CONFIG
            and result["qualified_timing"] is False and result["tapeout_ready"] is False
            and rows.keys() == SCENARIOS.keys(), "Unexpected timing coverage or claim")
    file_record(directory, "inputs/plan.json", result["plan_sha256"])
    corners = {r["corner"] for r in rows["frozen"]["cases"]}
    for scenario, row in rows.items():
        cases = row["cases"]
        require(len(cases) == len(corners) == 9 and {r["corner"] for r in cases} == corners,
                "Missing timing corner")
        for case in cases:
            file_record(directory, f"results/{scenario}-{case['corner']}.log", case["log_sha256"])
        for mode in ("setup", "hold"):
            require(all(r[mode]["paths"] == 6051 for r in cases)
                    and row[mode + "_ns"] == min(r[mode]["worst_ns"] for r in cases)
                    and row[f"max_{mode}_violations"] == max(r[mode]["violations"] for r in cases),
                    "Timing extrema or coverage changed")
    return dict(report_sha256=digest(path), matching_archive_logs=result["matching_archive_logs"],
                scenarios={s: {k: v for k, v in r.items() if k != "cases"} for s, r in rows.items()})


def layout_summary(out, design=tt.FROZEN):
    import submission_connectivity as connectivity
    import submission_layout as layout

    run = out / "layout"
    physical = layout.verify(run, design)
    require(physical == read_json(run / "readback.json"), "Layout readback changed")
    graph = connectivity.bind(out / "equivalence", out / "candidate/release" / (tt.TOP + ".v"),
                              out / "reference.cdl", design)
    require(graph["cdl_sha256"] == physical["cdl"], "LVS and proof use different schematics")
    return dict(report_sha256=digest(run / "readback.json"), circuit_pairs=physical["circuit_pairs"],
                antenna_categories=physical["antenna_categories"], connectivity=graph)


def verify_local(tag, report, commit, design=tt.FROZEN):
    """Reopen a completed attempt in place. No tools, network or private PDK required."""
    check_tag(tag)
    out = BUILD / "submission" / tag
    require(design in tt.DESIGNS and report.get("design") == design, "Submission design mismatch")
    require(report["schema"] == SCHEMA and report["tag"] == tag
            and report["status"] == "local-pass" and report["phase"] == "complete"
            and report["commit"] == commit, "Use a complete rehearsal of the current clean commit")
    require(all(report[k] is False for k in ("hosted", "submitted", "board_exercised", "fabrication_qualified"))
            and report["custom_gds_eligibility"] == "unconfirmed", "Unexpected scope of local report")
    gates, logs, diagnostics = report["gates"], report["logs"], report["diagnostics"]
    expected = {"workflow", "portable", "foundation", "witness", "chip", "rtl", "equivalence",
                "behavior", *BOUNDARIES, "package", "demo"}
    require("layout" in report, "Missing layout selection")
    if report["layout"] is not None:
        expected.add("layout")
        require(report["layout"] == layout_summary(out, design), "Layout evidence changed")
    require(type(diagnostics["requested"]) is bool, "Missing diagnostic selection")
    require(design == tt.FROZEN or not diagnostics["requested"], "Frozen diagnostics cannot accompany guard-03")
    selected = ("power", "timing", "current", "reply", "shift") if diagnostics["requested"] else ()
    require(diagnostics.keys() == {"requested", *selected},
            "Unexpected diagnostics")
    for name in selected:
        expected.add(name)
        require(diagnostics[name] == diagnostic_summary(name, out / name), "Diagnostic evidence changed")
    if "engineering" in gates or (out / "guard-evidence.json").exists():
        import submission_guard_review as guard
        expected.add("engineering")
        require(gates.get("engineering") == guard.readback(out, design, gates["demo"]),
                "Guard engineering receipts changed")
    require(logs.keys() == expected, "Missing or unexpected command receipts")
    for name, result in logs.items():
        require(result["exit_code"] == 0, f"{name} did not exit successfully")
        file_record(out, name + ".log", result["sha256"])
    package.source_inputs()
    counts = json.loads((out / "portable.log").read_text().splitlines()[0])
    require(gates["portable"] == portable_counts(counts), "Portable test counts changed")
    require(gates["resources"] == dict(action=tt.CURRENT.action, support=tt.CURRENT.support, pdk=tt.CURRENT.pdk,
                                        workflows={p: digest(ROOT / p) for p in WORKFLOWS}),
            "Workflow or TTIHP revision changed")
    for name, parent in (("foundation", "validation"), ("witness", "witness")):
        require(lean_summary(name, BUILD / parent / tag / "report.json") == gates[name], "Lean audit changed")
    require(gates["chip"] == chip_summary(out / "chip.json", read_json(out / "chip.log")["rows"]),
            "Chip manifest or warnings changed")
    rtl = BUILD / "release-rtl" / tag
    require(gates["rtl"] == verify_rtl(read_json(rtl / "report.json"), commit), "Regenerated RTL report changed")
    for name, sha in package.RTL.items():
        file_record(rtl / "src", name, sha)
    require(gates["inputs"] == package.inputs(out / "candidate", design), "Release inputs changed")
    require(gates["equivalence"] == equivalence.verify(out / "equivalence", design), "Equivalence evidence changed")
    counts = {m: boundary_count(m, json.loads((out / (m + ".log")).read_text())) for m in BOUNDARIES}
    require(gates["models"] == boundary_models(out, design), "Boundary model evidence changed")
    require(gates["behavior"] == verify_behavior(out / "behavior", design) and gates["boundaries"] == counts,
            "Gate evidence changed")
    require(gates["precheck"] == tt.verify(out / "precheck", design), "Precheck evidence changed")
    package.verify_package(out / "package", out / "precheck", gates["package"], design)
    require(gates["demo"] == verify_demo(out / "demo", design) and gates["demo"]["trace"] == gates["behavior"]["demo"],
            "Packaged pin traces changed")
    return out / "package" / package.ASSET


class Rehearsal:
    def __init__(self, tag, deps, trial=None, layout_bundle=None, *, design=tt.FROZEN, views=None, cdl=None,
                 guard_evidence=None, restored_timing=None):
        require(design in tt.DESIGNS, "Unknown submission design")
        require(design == tt.FROZEN or (not trial and not layout_bundle),
                "The archive and trial apply only to the frozen fallback")
        require(not (cdl and layout_bundle), "Select one reference schematic")
        require(guard_evidence is None or design == tt.GUARD, "Guard evidence requires guard-03")
        require(restored_timing is None or guard_evidence is not None, "Restored timing requires guard evidence")
        self.guard_evidence = guard_evidence
        self.restored_timing = restored_timing.absolute() if restored_timing is not None else None
        self.out = destination(tag)
        self.tag = tag
        self.deps = deps.resolve(strict=True)
        self.design = design
        self.views = views.resolve(strict=True) if views else self.deps / "views"
        self.cdl = cdl.resolve(strict=True) if cdl else None
        self.trial = trial.resolve(strict=True) if trial else None
        self.layout_bundle = layout_bundle.resolve(strict=True) if layout_bundle else None
        self.python = self.deps / "venv/bin/python"
        self.candidate = self.out / "candidate"
        self.precheck = self.out / "precheck"
        self.report = dict(schema=SCHEMA, commit=snapshot(), tag=tag, design=design,
                           status="running", hosted=False, submitted=False, board_exercised=False,
                           fabrication_qualified=False, custom_gds_eligibility="unconfirmed",
                           gates={}, logs={}, layout=None, diagnostics={"requested": trial is not None})
        self.out.mkdir(parents=True)

    def save(self, phase):
        self.report["phase"] = phase
        write(self.out / "report.json", self.report)
        print(f"{phase}  {self.out / 'report.json'}", flush=True)

    def command(self, name, argv, timeout=3600):
        self.save(name)
        path = self.out / (name + ".log")
        started = time.monotonic()
        result = run_captured(list(map(str, argv)), cwd=ROOT, timeout=timeout, log_path=path)
        self.report["logs"][name] = dict(sha256=digest(path), seconds=round(time.monotonic() - started, 2),
                                         exit_code=result.returncode)
        require(result.returncode == 0, f"{name} failed, see {path}")
        return result.stdout

    def script(self, name, script, *args, timeout=3600, python=sys.executable):
        return self.command(name, [python, "-B", ROOT / "scripts" / script, *args], timeout)

    def resources(self):
        package.source_inputs()
        if self.guard_evidence is not None:
            import submission_guard_review as guard
            guard.reopen_summary(guard.local(self.guard_evidence))
            # Fail before the long Lean and CAD jobs if an archived input is missing.
            guard.timing_reports(self.restored_timing)
        for path in (self.python, self.deps / "actionlint", self.deps / "heavy.lock"):
            require(path.is_file(), f"Missing local dependency {path}")
        file_record(self.deps, DEB, tt.release.UPSTREAM_DEB_SHA)
        for name, sha in tt.view_hashes(self.design).items():
            file_record(self.views, name, sha)
        tt.release.check_action(self.deps / "action", tt.CURRENT)
        support = subprocess.check_output(["git", "-C", self.deps / "support", "rev-parse", "HEAD"],
                                          text=True, timeout=15).strip()
        require(support == tt.CURRENT.support, "Wrong TT support revision")
        for image in (tt.release.PRECHECK_IMAGE, tt.release.CONVERTER_IMAGE):
            subprocess.run(["docker", "image", "inspect", image], check=True, stdout=subprocess.DEVNULL, timeout=30)
        if self.trial:
            from submission_timing import BASE_SDC, authority
            file_record(self.deps, "librelane-base.sdc", BASE_SDC)
            authority(self.trial)
        if self.layout_bundle:
            import submission_connectivity as connectivity
            connectivity.restore(self.layout_bundle, self.out / "reference.cdl")
        if self.cdl:
            from submission_layout import SCHEMATICS
            file_record(self.cdl.parent, self.cdl.name, SCHEMATICS[self.design])
            shutil.copyfile(self.cdl, self.out / "reference.cdl")
            file_record(self.out, "reference.cdl", SCHEMATICS[self.design])
        if self.trial or self.layout_bundle or self.cdl:
            from streaming_8x4_e982_native import IMAGE
            subprocess.run(["docker", "image", "inspect", IMAGE],
                           check=True, stdout=subprocess.DEVNULL, timeout=30)
        tt.check_pdk(self.deps / "pdk")
        models = self.deps / "pdk" / tt.PDK / "libs.ref/sg13cmos5l_stdcell/verilog"
        equivalence.tools(self.deps / "tools/oss-cad-suite")
        file_record(models.parent / "lib", equivalence.LIBERTY, equivalence.LIB_SHA)
        require(behavior.model_revision(models) == tt.CURRENT.pdk, "Wrong PDK installation")
        for name, sha in behavior.PDK_MODELS.items():
            file_record(models, name, sha)
        self.command("workflow", [self.deps / "actionlint", *WORKFLOWS], 60)
        self.report["gates"]["resources"] = dict(action=tt.CURRENT.action, support=tt.CURRENT.support,
                                                  pdk=tt.CURRENT.pdk,
                                                  workflows={p: digest(ROOT / p) for p in WORKFLOWS})
        return models

    def source(self):
        gates = self.report["gates"]
        gates["portable"] = portable_counts(json.loads(self.script("portable", "check-submission.py", "--portable")))
        for gate, parent in (("foundation", "validation"), ("witness", "witness")):
            self.script(gate, f"check-{gate}.py", "--tag", self.tag, timeout=10800)
            path = BUILD / parent / self.tag / "report.json"
            gates[gate] = lean_summary(gate, path)
        manifest = self.out / "chip.json"
        checks = json.loads(self.script("chip", "check-chip-manifest.py", "--emit", "--manifest", manifest, "--json"))
        gates["chip"] = chip_summary(manifest, checks["rows"])
        self.script("rtl", "check-release-rtl.py", "--tag", self.tag, "--simulate")
        rtl = BUILD / "release-rtl" / self.tag
        gates["rtl"] = verify_rtl(read_json(rtl / "report.json"), self.report["commit"])
        gates["inputs"] = package.copy_inputs(self.candidate, self.views, rtl / "src", self.design)
        directory = self.out / "equivalence"
        self.script("equivalence", "submission_equivalence.py", "--candidate", self.candidate,
                    "--deps", self.deps, "--out", directory, "--design", self.design, timeout=1500)
        gates["equivalence"] = equivalence.verify(directory, self.design)
        tt.stage(self.precheck, self.candidate / "release", self.design)

    def simulate(self, models):
        tools = (self.deps / "tools/oss-cad-suite/bin").resolve(strict=True)
        vvp = tools / "vvp"
        common = ["--release", self.candidate, "--design", self.design, "--models", models,
                  "--iverilog", tools / "iverilog"]
        directory = self.out / "behavior"
        self.script("behavior", "streaming_8x4_jane_street_behavior.py", "--suite", "all",
                    *common, "--vvp", vvp, "--out", directory, timeout=10800)
        self.report["gates"]["behavior"] = verify_behavior(directory, self.design)
        counts = {}
        for mode in BOUNDARIES:
            rows = json.loads(self.script(mode, "streaming_8x4_timing_boundaries.py", vvp, mode,
                                          *common, "--out", self.out / mode, timeout=7200))
            counts[mode] = boundary_count(mode, rows)
        self.report["gates"]["boundaries"] = counts
        self.report["gates"]["models"] = boundary_models(self.out, self.design)

    def physical(self, models):
        self.save("precheck")
        gates = self.report["gates"]
        gates["precheck"] = tt.run(self.precheck, self.deps, self.python, self.deps / "heavy.lock",
                                   design=self.design)
        directory = self.out / "package"
        self.script("package", "submission_package.py", "pack", directory, self.candidate, self.precheck,
                    self.deps / DEB, "--design", self.design, python=self.python, timeout=600)
        receipt = read_json(directory / "receipt.json")
        require(receipt["hosted"] is False and receipt["submitted"] is False, "Wrong artifact scope")
        file_record(directory, package.ASSET, receipt["asset_sha256"])
        file_record(directory, "tt_submission-local-preview.zip", receipt["preview_sha256"])
        require(tt.verify(self.precheck, self.design) == gates["precheck"]
                and package.inputs(self.candidate, self.design) == gates["inputs"],
                "Precheck evidence or candidate changed")
        gates["package"] = receipt
        demo = self.out / "demo"
        self.script("demo", "demo-entry.py", "--sensor", "--asset", directory / package.ASSET,
                    "--models", models, "--out", demo, "--design", self.design)
        gates["demo"] = verify_demo(demo, self.design)
        require(gates["demo"]["trace"] == gates["behavior"]["demo"], "Packaged demo differs from source run")

    def diagnostics(self):
        if self.layout_bundle or self.cdl:
            self.script("layout", "submission_layout.py", "--deps", self.deps,
                        "--design", self.design, "--views", self.candidate / "release",
                        "--out", self.out / "layout", "--cdl", self.out / "reference.cdl", timeout=2400)
            self.report["layout"] = layout_summary(self.out, self.design)
        if self.guard_evidence is not None:
            import submission_guard_review as guard
            folder = guard.local(self.guard_evidence)
            extra = ["--restored-timing", self.restored_timing] if self.restored_timing else []
            self.script("engineering", "submission_guard_review.py", "--verify", "--deps", self.deps,
                        "--tag", self.guard_evidence, *extra, timeout=1200)
            gates = self.report["gates"]
            gates["engineering"] = guard.attach(self.out, folder, self.design, gates["demo"])
        if self.trial is None:
            return
        reports = self.report["diagnostics"]
        for name, script, args in (("power", "submission_power.py", []),
                                   ("timing", "submission_timing.py", ["--deps", self.deps]),
                                   ("current", "submission_extract.py",
                                    ["--deps", self.deps, "--revision", "current", "--sta"])):
            directory = self.out / name
            self.script(name, script, "--trial", self.trial, "--out", directory, *args, timeout=2400)
            reports[name] = diagnostic_summary(name, directory)
            if name in ("timing", "current"):
                rows = reports[name]["scenarios"]
                print(name, "draft extraction, stock SDC, worst hold (ns)", rows["stock"]["hold_ns"], flush=True)
        for name, flag, source in (("reply", "--proof", "equivalence"), ("shift", "--corpus", "behavior")):
            directory = self.out / name
            self.script(name, f"submission_{name}_hold.py", "--deps", self.deps, flag, self.out / source,
                        "--timing", self.out / "current/timing", "--out", directory, timeout=2400)
            reports[name] = diagnostic_summary(name, directory)

    def run(self):
        started = time.monotonic()
        try:
            self.save("resources")
            models = self.resources()
            self.source()
            self.simulate(models)
            self.physical(models)
            self.diagnostics()
            commit = snapshot()
            require(commit == self.report["commit"], "Source commit changed during rehearsal")
            self.save("readback")
            complete = dict(self.report, status="local-pass", phase="complete")
            verify_local(self.tag, complete, commit, self.design)
            with (self.out / "review.md").open("x", encoding="utf-8") as stream:
                stream.write(review.render(complete))
            self.report = complete
        except BaseException as error:
            self.report.update(status="failed", error=repr(error))
            raise
        finally:
            self.report["seconds"] = round(time.monotonic() - started, 2)
            self.save(self.report["phase"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tag", help="local attempt name, required with --resources or --verify")
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--portable", action="store_true", help="test the entry and host interface with Python alone")
    mode.add_argument("--resources", type=Path, help="prepared local dependencies")
    mode.add_argument("--verify", action="store_true", help="reopen a completed rehearsal without running CAD")
    parser.add_argument("--compare-run", metavar="ID",
                        help="with --verify, download a completed Pinwheel release run and compare to local evidence")
    parser.add_argument("--trial", type=Path, help="audit restored DC data and run archived and current timing")
    parser.add_argument("--layout-bundle", type=Path, help="also compare every gate terminal and rerun LVS and antenna")
    tt.add_design(parser)
    parser.add_argument("--views", type=Path, help="directory with the three pinned physical inputs")
    parser.add_argument("--reference-cdl", type=Path, help="exact private schematic for strict LVS and antenna")
    parser.add_argument("--guard-evidence", help="replay and attach a local guard-03 engineering tag")
    parser.add_argument("--restored-timing", type=Path, help="separate directory with the missing timing folders")
    args = parser.parse_args()
    if args.restored_timing is not None and args.guard_evidence is None:
        parser.error("--restored-timing requires --guard-evidence")
    if args.guard_evidence is not None and (not args.resources or args.design != tt.GUARD):
        parser.error("--guard-evidence requires --resources and --design guard-03")
    if (args.views or args.reference_cdl) and not args.resources:
        parser.error("--views and --reference-cdl require --resources")
    if args.design != tt.FROZEN and (args.trial or args.layout_bundle or args.portable):
        parser.error("The archived diagnostics require frozen. Portable tests cover both designs.")
    if sys.version_info < (3, 12) or not __debug__:
        parser.error("Use Python 3.12+ with assertions enabled")
    if args.compare_run is not None and not args.verify:
        parser.error("--compare-run requires --verify")
    if args.portable:
        if args.tag or args.trial or args.layout_bundle:
            parser.error("--portable uses only the current public checkout")
        print(json.dumps(portable_tests(), sort_keys=True))
        return
    if args.tag is None:
        parser.error("--tag is required for a full rehearsal or its readback")
    if args.verify:
        if args.trial or args.layout_bundle:
            parser.error("--verify uses the diagnostic selection in the completed report")
        check_tag(args.tag)
        report = read_json(BUILD / "submission" / args.tag / "report.json")
        asset = verify_local(args.tag, report, snapshot(), args.design)
        summary = BUILD / "submission" / args.tag / "review.md"
        require(summary.read_text(encoding="utf-8") == review.render(report), "Local review changed")
        print("Verified local rehearsal of", report["commit"])
        print(digest(asset), asset)
        print(summary)
        if args.compare_run is not None:
            from submission_downloads import collect
            collect(args.compare_run, report, lambda path: verify_demo(path, args.design), snapshot)
        return
    os.environ["PINWHEEL_TOOLS"] = str((args.resources / "tools").resolve(strict=True))
    os.environ["PYTHONDONTWRITEBYTECODE"] = "1"
    os.environ.setdefault("LEAN_NUM_THREADS", "4")
    rehearsal = Rehearsal(args.tag, args.resources, args.trial, args.layout_bundle,
                          design=args.design, views=args.views, cdl=args.reference_cdl,
                          guard_evidence=args.guard_evidence, restored_timing=args.restored_timing)
    rehearsal.run()
    print("Local competition rehearsal passed. No hosted result, eligibility decision or fabrication approval.")
    print(rehearsal.out / "review.md")
    print(rehearsal.out / "package" / package.ASSET)


if __name__ == "__main__":
    main()
