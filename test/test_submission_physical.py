"""Readback controls for timing coverage and the independent stock route."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_timing as timing
import submission_stock as stock
from submission_sta_native import check


class TimingTests(unittest.TestCase):
    def test_raw_path_census_rejects_duplicate_or_inconsistent_slacks(self):
        lines = [f"PINWHEEL_COVERAGE_PATH\tmin\tcell{i}/D\t0.031" for i in range(6051)]
        lines[11] = "PINWHEEL_COVERAGE_PATH\tmin\tcell11/D\t-0.001"
        stats = timing.path_stats("\n".join(lines), "min", -0.001)
        self.assertEqual((stats["endpoint"], stats["violations"]), ("cell11/D", 1))
        for records, worst in [(lines, 0.001), (lines[1:], -0.001), (lines + [lines[0]], -0.001),
                               (lines[1:] + [lines[2]], -0.001), (lines[:-1] + [lines[-1].replace("0.031", "nan")], -0.001)]:
            with self.assertRaises(ValueError):
                timing.path_stats("\n".join(records), "min", worst)

    def test_changed_worker_input_refused(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "test.sdc"
            path.write_bytes(b"original")
            value = hashlib.sha256(b"original").hexdigest()
            check(path, value)
            path.write_bytes(b"mistake")
            with self.assertRaises(ValueError):
                check(path, value)

    def test_identify_register_feedback_without_waiving_it(self):
        lines = []
        for i in range(6051):
            slack = -0.01 if i < 3 else 0.02
            start = ("u1/Q", "u1/Q", "ui_in[0]")[i] if i < 3 else f"u{i}/Q"
            lines.extend((f"PINWHEEL_COVERAGE_PATH\tmin\tu{i}/D\t{slack}",
                          f"PINWHEEL_HOLD_START\tu{i}/D\t{start}"))
        text = "\n".join(lines)
        self.assertEqual(timing.hold_paths(text, "u0/D"), dict(start="u1/Q", feedback=1,
                         register_to_register=2, worst_feedback_ns=-0.01))
        self.assertEqual(timing.path_stats(text, "min", -0.01)["violations"], 3)
        with self.assertRaisesRegex(ValueError, "launch pins"):
            timing.hold_paths(text + "\n" + lines[-1], "u0/D")

    def test_hold_only_probe_cannot_change_setup(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            for scenario, budget in {"stock": "0.25", **timing.HOLD_PROBES}.items():
                log = out / f"{scenario}-test.log"
                log.write_text("".join(f"PINWHEEL_COVERAGE_PATH\tmin\tu{i}\t{0.24-float(budget)}\n"
                                       f"PINWHEEL_COVERAGE_PATH\tmax\tu{i}\t1.1\n" for i in range(6051)))
            stats = timing.compare_budgets(out, ["test"])
            self.assertEqual(stats["distinct_hold_failures"], 6051)
            self.assertAlmostEqual(stats["inferred_zero_slack_uncertainty_ns"], 0.24)
            log.write_text(log.read_text().replace("\t1.1\n", "\t1.2\n", 1))
            with self.assertRaisesRegex(ValueError, "changed setup"):
                timing.compare_budgets(out, ["test"])

    def test_incomplete_synthesis_cannot_start_a_corpus_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stock.write(root / "execution.json", dict(mode="synthesis-only", status="incomplete"))
            with patch.object(stock.harden, "exercise_candidate") as sim, self.assertRaises(ValueError):
                stock.exercise_synthesis(root, root, root)
            sim.assert_not_called()

    def test_stock_and_frozen_roles_are_distinct(self):
        self.assertNotEqual(stock.STOCK, stock.harden.NOVEMBER)
        self.assertEqual(stock.STOCK.pdk, stock.CURRENT.pdk)
        self.assertEqual(stock.input_hashes().keys(), set(stock.harden.BASELINE))
        self.assertTrue(all(not k.startswith("release/") for k in stock.input_hashes()))
        with patch.dict(stock.INPUTS, {"src/core.sv": "0" * 64}), self.assertRaises(ValueError):
            stock.input_hashes()

    def test_no_hardening_from_changed_staging(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)
            stock.write(out / "stage.json", dict(schema="pinwheel.streaming-8x4-tt-clean-stage.v1",
                                                handoff_sha256=stock.harden.NOVEMBER.handoff))
            with patch.object(stock.harden, "capture") as docker, self.assertRaisesRegex(ValueError, "inputs changed"):
                stock.harden.run(out, out, out, 1, 1, "1g", flow=stock.STOCK)
            docker.assert_not_called()

    def test_synthesis_is_never_a_layout(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            stock.write(root / "execution.json", dict(mode="synthesis-only", status="pass", exit_code=0))
            with self.assertRaisesRegex(ValueError, "no successful terminal full flow"):
                stock.harden.review_candidate(root, flow=stock.STOCK)

    def test_period_tolerance_applies_only_to_setup_readback(self):
        lines = "\n".join(f"PINWHEEL_COVERAGE_PATH\tmax\tu{i}/D\t231.554544" for i in range(6051))
        with self.assertRaisesRegex(ValueError, "does not match"):
            timing.path_stats(lines, "max", 231.55455)
        self.assertEqual(timing.path_stats(lines, "max", 231.55455, True)["violations"], 0)
        with self.assertRaisesRegex(ValueError, "does not match"):
            timing.path_stats(lines.replace("max", "min"), "min", 231.55455, True)
        with self.assertRaisesRegex(ValueError, "range"):
            timing.path_stats(lines, "max", 9, True)


if __name__ == "__main__":
    unittest.main()
