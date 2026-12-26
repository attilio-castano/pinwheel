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
