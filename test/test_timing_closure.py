"""Pure reader controls for the physical timing screen."""
import hashlib
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_closure as timing


class ScreenTests(unittest.TestCase):
    def test_six_places_or_fail(self):
        self.assertEqual(timing.fs("-0.000001"), -1)
        self.assertEqual(timing.fs("1.165391"), 1165391)
        for value in ("-0.1", "0.0000009", "3ps", "1e-6", "nan"):
            with self.assertRaises(ValueError):
                timing.fs(value)

    @patch.object(timing, "ENDPOINTS", hashlib.sha256(b"x/D\n").hexdigest())
    def test_join_by_endpoint(self):
        a = "PINWHEEL_COVERAGE_PATH\tmax\tx/D\t2.000000\n"
        b = "PINWHEEL_HOLD_START\tx/D\tx/Q\n"
        c = "PINWHEEL_COVERAGE_PATH\tmin\tx/D\t-0.014009\n"
        self.assertEqual(timing.read_case(a + b + c), {"x/D": ("x/Q", -14009, 2000000)})
        for mutant in (a + b, b + c, a + c, a + b + b + c, a + b + c + c,
                       a + b.replace("x/D", "z/D") + c, (a + b + c).replace("x/D", "y/D")):
            with self.assertRaises(ValueError):
                timing.read_case(mutant)

    def test_different_controlling_cases_and_multiple_starts(self):
        m = {"fast": {"x/D": ("x/Q", -19, 100)}, "slow": {"x/D": ("y/Q", -8, 33)}}
        s = timing.summarize(m)
        self.assertEqual((s["failing_hold_endpoints"], s["failing_worst_pairs"], s["failing_feedback_pairs"]),
                         (1, 2, 1))
        options = {"small": (20, 30), "large": (25, 32)}
        result = "x/D\t20\t32\tsmall\n"
        self.assertEqual(timing.verify_choices(result, m, options, 1), {"x/D": "small"})
        for mutant in ("", result * 2, result.replace("20", "19"), result.replace("32", "100"),
                       result.replace("small", "large")):
            with self.assertRaises(ValueError):
                timing.verify_choices(mutant, m, options, 1)
        self.assertNotEqual(timing.matrix_hash(m), timing.matrix_hash({"fast": m["fast"]}))
        self.assertEqual(timing.verify_choices("x/D\t21\t31\tnone", m, options, 2), {"x/D": "none"})
