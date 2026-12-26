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
        report = dict(schema=run.SCHEMA, tag="demo", status="local-pass",
                      phase="complete", commit="base", hosted=False, submitted=False, board_exercised=False,
                      fabrication_qualified=False, custom_gds_eligibility="unconfirmed", gates={}, logs={},
                      diagnostics={"requested": False})
        for changes in (dict(schema="pinwheel.local-submission.v1"), dict(commit="other"),
                        dict(tag="wrong"), dict(status="running"),
                        dict(phase="package"), dict(submitted=True), dict(hosted=True),
                        dict(custom_gds_eligibility="approved"), dict()):
            with self.subTest(changes=changes), self.assertRaises(ValueError):
                run.verify_local("demo", {**report, **changes}, "base")
        with self.assertRaises(ValueError):
            run.verify_local("../demo", report, "base")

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
