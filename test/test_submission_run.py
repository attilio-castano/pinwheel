"""Controls for the single-command local rehearsal."""
import importlib.util
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

SCRIPTS = Path(__file__).resolve().parents[1] / "scripts"
sys.path.insert(0, str(SCRIPTS))
spec = importlib.util.spec_from_file_location("submission_run", SCRIPTS / "check-submission.py")
run = importlib.util.module_from_spec(spec)
spec.loader.exec_module(run)


class RehearsalTests(unittest.TestCase):
    def test_empty_or_missing_portable_suite_is_not_a_pass(self):
        counts = dict.fromkeys(run.PORTABLE, 1)
        self.assertEqual(run.portable_counts(counts), counts)
        for invalid in ({}, {**counts, "extra": 1}, {**counts, run.PORTABLE[0]: 0},
                        {**counts, run.PORTABLE[1]: True}):
            with self.assertRaises(ValueError):
                run.portable_counts(invalid)

    def test_review_never_promotes_a_partial_or_hosted_attempt(self):
        record = dict(status="local-pass", phase="complete", hosted=False, submitted=False,
                      board_exercised=False, fabrication_qualified=False, custom_gds_eligibility="unconfirmed")
        for change in (dict(status="failed"), dict(phase="readback"), dict(hosted=True),
                       dict(submitted=True), dict(fabrication_qualified=True),
                       dict(custom_gds_eligibility="approved")):
            with self.assertRaises(ValueError):
                run.review.render({**record, **change})
        self.assertIn("skipped", run.review.physical(dict(requested=False)))

    def test_timing_summary_checks_each_saved_log_and_preserves_negative_slack(self):
        import submission_timing as timing
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "inputs").mkdir()
            (root / "results").mkdir()
            plan = root / "inputs/plan.json"
            plan.write_text("{}")
            rows = {}
            for name in timing.SCENARIOS:
                cases = []
                for index in range(9):
                    path = root / "results" / f"{name}-corner{index}.log"
                    path.write_text(f"{name} {index}")
                    cases.append(dict(corner=f"corner{index}", log_sha256=run.digest(path),
                                      setup=dict(paths=6051, violations=0, worst_ns=0.5),
                                      hold=dict(paths=6051, violations=1, worst_ns=-0.05)))
                rows[name] = dict(cases=cases, setup_ns=0.5, hold_ns=-0.05,
                                  max_setup_violations=0, max_hold_violations=1)
            receipt = dict(schema="pinwheel.submission-sta.v1", scenarios=rows, plan_sha256=run.digest(plan),
                           archive=timing.AUTHORITY, matching_archive_logs=9, qualified_timing=False,
                           tapeout_ready=False, target_gds_sha256=run.tt.release.GDS,
                           stock_sdc_sha256=timing.BASE_SDC, stock_pdk_config_sha256=timing.CONFIG)
            run.write(root / "readback.json", receipt)
            saved = run.diagnostic_summary("timing", root)
            power = dict(cases=12, max_drop_mv=40, peak_ratio=0.8, outside_table=37)
            current = dict(scenarios=dict(frozen=saved["scenarios"]["frozen"],
                                          stock=dict(saved["scenarios"]["stock"], hold_ns=-0.057)))
            reply = dict(guarded_pairs=244, observed_pairs=4298)
            shift = dict(samples=dict(crc=dict(fall=dict(still_selected=2))), fall_ns=dict(crc=-0.001, request=-0.03),
                         max_violations=dict(max_slew=0, max_capacitance=1, max_fanout=0))
            review = run.review.physical(dict(requested=True, timing=saved, power=power, current=current,
                                              reply=reply, shift=shift))
            self.assertIn("Stock LibreLane constraints | +0.500 | -50.000 | 1", review)
            self.assertIn("Current tools, stock LibreLane constraints | +0.500 | -57.000 | 1", review)
            self.assertIn("-1.000 ps", review)
            self.assertIn("0, 1 and 0 respectively", review)
            self.assertIn("37 observations outside", review)
            rows["stock"]["hold_ns"] = 0.0
            run.write(root / "readback.json", receipt)
            with self.assertRaisesRegex(ValueError, "extrema"):
                run.diagnostic_summary("timing", root)
            rows["stock"]["hold_ns"] = -0.05
            run.write(root / "readback.json", receipt)
            path.write_text("wrong log")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                run.diagnostic_summary("timing", root)

    def test_power_summary_requires_observed_peak(self):
        import submission_power as power
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            case = dict(drop_mv=30, peak_ratio=0.9, outside_table=5)
            data = dict(schema="pinwheel.submission-power.v1", reports=power.REPORTS, cases=[case] * 12,
                        target_gds_sha256=run.tt.release.GDS, solver_rerun=False, transient_droop_analyzed=False,
                        qualified_em=False, qualified_ir_drop=False, max_drop_mv=30, peak_ratio=0.9)
            run.write(root / "readback.json", data)
            self.assertEqual(run.diagnostic_summary("power", root)["outside_table"], 60)
            for change in (dict(max_drop_mv=28), dict(peak_ratio=0.5), dict(cases=[case] * 11),
                           dict(qualified_em=True), dict(solver_rerun=True)):
                run.write(root / "readback.json", {**data, **change})
                with self.assertRaises(ValueError):
                    run.diagnostic_summary("power", root)

    def test_only_documented_experimental_clock_warning_is_allowed(self):
        path = run.ROOT / "info.yaml"
        warning = dict(kind="warning", copy="manifest program_clocks", field="ethernet_sni_tx",
                       actual=60_000_000, expected=50_000_000)
        self.assertEqual(run.chip_summary(path, [warning])["warnings"], [warning])
        for rows in ([], [dict(kind="mismatch")], [dict(warning, field="i2c")],
                     [dict(warning, actual=61_000_000)], [warning, warning]):
            with self.assertRaises(ValueError):
                run.chip_summary(path, rows)

    def test_readback_requires_complete_local_receipts_for_this_commit(self):
        report = dict(schema=run.SCHEMA, tag="demo", design="frozen", status="local-pass",
                      phase="complete", commit="base", hosted=False, submitted=False, board_exercised=False,
                      fabrication_qualified=False, custom_gds_eligibility="unconfirmed", gates={}, logs={},
                      diagnostics={"requested": False}, layout=None)
        for changes in (dict(schema="pinwheel.local-submission.v1"), dict(commit="other"),
                        dict(tag="wrong"), dict(status="running"),
                        dict(phase="package"), dict(submitted=True), dict(hosted=True),
                        dict(custom_gds_eligibility="approved"), dict()):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                run.verify_local("demo", {**report, **changes}, "base")
        with self.assertRaises(ValueError):
            run.verify_local("../demo", report, "base")

    def test_design_is_selected_independently_of_local_receipts(self):
        with self.assertRaisesRegex(ValueError, "design mismatch"):
            run.verify_local("tag", {"design": "guard-03"}, "sha")
        with self.assertRaisesRegex(ValueError, "design mismatch"):
            run.verify_local("tag", {"design": "frozen"}, "sha", "guard-03")
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            for args in (dict(trial=root), dict(layout_bundle=root)):
                with self.assertRaisesRegex(ValueError, "frozen fallback"):
                    run.Rehearsal("tag", root, design="guard-03", **args)
            with self.assertRaisesRegex(ValueError, "Guard evidence"):
                run.Rehearsal("tag", root, guard_evidence="guard-release-01")
            with self.assertRaisesRegex(ValueError, "requires guard evidence"):
                run.Rehearsal("tag", root, design="guard-03", restored_timing=root)
            with self.assertRaisesRegex(ValueError, "one reference"):
                run.Rehearsal("tag", root, layout_bundle=root, cdl=root)

    def test_missing_mode_case_or_source_fails(self):
        report = dict(source_commit="base", worktree_clean=True, passed=True, rtl_identical=True,
                      rtl=[dict(file=k, generated=v) for k, v in run.package.RTL.items()],
                      simulation=dict(modes={mode: dict(cases=list(run.BRINGUP), passed=True)
                                             for mode in ("default", "standard", "fast")}), circt_version="test")
        self.assertEqual(run.verify_rtl(report, "base")["simulations"], 12)
        with self.assertRaises(ValueError):
            run.verify_rtl(report, "another")
        report["simulation"]["modes"]["fast"]["cases"].pop()
        with self.assertRaises(ValueError):
            run.verify_rtl(report, "base")
        del report["simulation"]["modes"]["fast"]
        with self.assertRaises(ValueError):
            run.verify_rtl(report, "base")

    def test_model_provenance_and_boundary_counts(self):
        path = Path("/pdk/ciel/ihp-sg13/versions") / run.tt.CURRENT.pdk / run.tt.PDK
        self.assertEqual(run.behavior.model_revision(path / "libs.ref/sg13cmos5l_stdcell/verilog"),
                         run.tt.CURRENT.pdk)
        self.assertIsNone(run.behavior.model_revision(Path("/vendor")))
        self.assertEqual(run.boundary_count("host", dict(stable=[1, 2], perturbations=list(range(6)))), 8)
        with self.assertRaises(ValueError):
            run.boundary_count("host", dict(stable=[1], perturbations=list(range(7))))
        for mode in ("serial", "uart", "i2c"):
            with self.assertRaises(ValueError):
                run.boundary_count(mode, [])

    def test_no_reuse_or_alias_of_workspaces(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            with patch.object(run, "BUILD", root / "build"):
                target = run.destination("clean-01")
                self.assertEqual(target, root / "build/submission/clean-01")
                (root / "build/witness/clean-01").mkdir(parents=True)
                for tag in ("clean-01", "..", "a/b", "", "-x", ".x", "a" * 65):
                    with self.assertRaises(ValueError):
                        run.destination(tag)
                (root / "build/validation").symlink_to(root)
                with self.assertRaises(ValueError):
                    run.destination("clean-02")

    def test_failed_or_changed_checkout_never_reports_pass(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            with patch.object(run, "BUILD", root / "build"), patch.object(run, "snapshot", return_value="A"):
                attempt = run.Rehearsal("incomplete", root)
                with self.assertRaisesRegex(ValueError, "Missing local dependency"):
                    attempt.run()
                report = run.read_json(attempt.out / "report.json")
                self.assertEqual((report["status"], report["phase"]), ("failed", "resources"))
                self.assertFalse(report["submitted"] or report["hosted"] or report["fabrication_qualified"])
                attempt = run.Rehearsal("drift", root)
                with patch.object(attempt, "resources"), patch.object(attempt, "source"), \
                        patch.object(attempt, "simulate"), patch.object(attempt, "physical"), \
                        patch.object(run, "snapshot", return_value="B"), self.assertRaisesRegex(ValueError, "Source commit"):
                    attempt.run()
                self.assertEqual(run.read_json(attempt.out / "report.json")["status"], "failed")


if __name__ == "__main__":
    unittest.main()
