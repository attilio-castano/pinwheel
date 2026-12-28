"""Check grouped minima, pruning and changed critical paths under ideal phases."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_shifted as shifted
import timing_skew_load as loaded


class LoadedSkew(unittest.TestCase):
    def setUp(self):
        self.clocks = {"_1_": "a", "_2_": "b", "_3_": "c"}
        self.names = ["origin", "a", "b", "c"]
        self.plans = {"moved": {"delays_fs": [0, 5, 7, 0]}, "same": {"delays_fs": [0, 0, 0, 0]}}
        self.groups, self.values = loaded.vectors(self.clocks, self.names, self.plans)
        self.matrix = {"case": {"_2_/D": ("_1_/Q", 8, 4), "_3_/D": ("rst_n", 16, 41)},
                       "easy": {"_3_/D": ("_3_/Q", 39, 40), "uo_out[2]": ("_2_/Q", 50, 50)}}
        self.targets = [4, 2]
        self.tests, self.upper, self.skipped = loaded.bounds(self.matrix, self.values, self.targets)
        self.text = ""
        for m, slacks in (("min", (10, 8, 15)), ("max", (4, 6, 6))):
            self.text += f"PINWHEEL_PHASE\t{m}\tports\t0\n"
            for i, (q, x) in enumerate(zip((3, 1, 2), slacks, strict=True)):
                self.text += f"PINWHEEL_PHASE\t{m}\tq{i}\t1\nPINWHEEL_PHASE_PATH\t_{q}_/Q\t_2_/D\t0.{x:06d}\n"

    def read(self, text):
        return loaded.read_groups(text, self.groups, self.tests["case"], self.matrix["case"])

    def test_new_winner_in_both_directions(self):
        self.assertEqual(self.tests, {"case": {"min": {"_2_/D"}, "max": {"_2_/D"}}})
        self.assertEqual(self.upper, {"min": [6, 8], "max": [11, 4]})
        self.assertEqual(self.skipped, {"min": [16, 16], "max": [33, 40]})
        result = loaded.score({"case": self.read(self.text)}, self.values, self.plans,
                              self.targets, self.upper, self.skipped, True)
        for mode, q, worst in (("min", "_3_/Q", 3), ("max", "_2_/Q", 6)):
            sample = result["moved"][mode]
            self.assertEqual((sample["start"], sample["slack_fs"], sample["newly_winning"]), (q, worst, 1))
            self.assertEqual(sample["miss_count"], int(mode == "min"))
            self.assertEqual(result["same"][mode]["slack_fs"], 8 if mode == "min" else 4)
        self.assertEqual(result["moved"]["min"]["gap_fs"], -1)

    def test_guard_can_retain_an_endpoint_above_the_global_minimum(self):
        tests, _, _ = loaded.bounds(self.matrix, self.values, [16, 2])
        self.assertIn("_3_/D", tests["case"]["min"])
        skipped = dict(self.skipped, min=[3, 8])
        with self.assertRaisesRegex(ValueError, "missed"):
            loaded.score({"case": self.read(self.text)}, self.values, self.plans, self.targets,
                         self.upper, skipped, True)

    def test_bad_launches_and_coverage_fail(self):
        for bad in (self.text.replace("q1", "q0", 1), self.text + self.text,
                    self.text.replace("0.000008", "0.000007"), self.text.replace("_1_/Q", "_3_/Q", 1),
                    self.text.replace("_2_/D", "_1_/D", 1), self.text.replace("ports\t0", "ports\t1"),
                    self.text.replace("0.000004", "0.000005"), self.text.replace("0.000008", "0.000009")):
            with self.assertRaises(ValueError):
                self.read(bad)

    def test_compressed_groups_replay_exactly_and_are_schedule_specific(self):
        # Early and late need different winners in this sample.
        plans = {"test": {"delays_fs": [0, 18000, 42000], "target_fs": 0, "uniform": True}}
        vectors = {"a/Q": (18000,), "b/D": (42000,), "rst_n": (0,)}
        scores = {"test": {"min": {"slack_fs": 46000, "unqueried_lower_fs": 50000},
                           "max": {"slack_fs": 82000, "unqueried_lower_fs": 125000}}}
        paths = {"x": {("min", "b/D"): [(70000, "a/Q"), (100000, "rst_n")],
                       ("max", "b/D"): [(58000, "a/Q"), (45000, "rst_n")]},
                 "y": {("min", "b/D"): [(81000, "a/Q")]}}
        text = shifted.header(plans) + "".join(shifted.pack(n, plans, paths, vectors, scores) for n in (5, 6))
        self.assertNotIn("81000", text)
        with redirect_stdout(StringIO()):
            result = shifted.verify(text, plans, True)
            self.assertEqual(result["test"][5, "min"], (46000, 21000))
            self.assertEqual(result["test"][6, "max"], (82000, 82000))
            for bad in (text.replace("70000", "70001"), text.replace("50000", "46000"),
                        text.replace("82000", "82001"), text + text.splitlines()[2] + "\n",
                        text.replace("6\tmax", "4\tmax")):
                with self.assertRaises(ValueError):
                    shifted.verify(bad, plans, True)
            plans["test"]["delays_fs"][1] += 1
            with self.assertRaisesRegex(ValueError, "Different clock schedule"):
                shifted.verify(text, plans, True)

    def test_input_path_and_terminal_identity(self):
        text = self.text.replace("min\tports\t0", "min\tports\t1\nPINWHEEL_PHASE_PATH\trst_n\t_2_/D\t0.000009")
        self.assertIn((9, "rst_n"), self.read(text)["min", "_2_/D"])
        end = '    puts "PINWHEEL_ELECTRICAL_COMPLETE $corner"'
        extra = loaded.probe(end, self.groups, self.tests)
        self.assertTrue(extra.endswith(end))
        self.assertNotIn("set_clock", extra)
        self.assertIn("set capture(case,min) {_2_/D}", extra)
        for clocks, names in (({"q]": "a"}, ["origin", "a"]), (self.clocks, self.names[:-1])):
            with self.assertRaises(ValueError):
                loaded.vectors(clocks, names, self.plans)
        with self.assertRaisesRegex(ValueError, "Nonnegative"):
            loaded.vectors(self.clocks, self.names, {"bad": {"delays_fs": [0, -1, 0, 0]}})
