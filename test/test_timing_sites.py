"""Geometry in nm from the independent DEF readback and the private D screen."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_calibration as calibration
import timing_sites as sites


class Reach(unittest.TestCase):
    def test_centers_require_four_contiguous_sites_in_one_orientation(self):
        fillers = {"a": (0, 0, 960, "N"), "b": (960, 0, 1440, "N"), "c": (2400, 0, 960, "FN"),
                   "d": (3840, 0, 960, "FN"), "e": (960, 3780, 1920, "FS")}
        rows = sites.centers(fillers)
        self.assertEqual(rows, {1890: [960, 1440], 5670: [1920]})
        for x in range(-1000, 5000, 83):
            for y in range(0, 9000, 197):
                brute = min(abs(x - u) + abs(y - v) for v, xs in rows.items() for u in xs)
                self.assertEqual(sites.nearest(rows, (x, y)), brute)
        with self.assertRaisesRegex(ValueError, "No candidate"):
            sites.centers({"a": (0, 0, 1440, "N")})

    def test_exact_radius_bound_is_inclusive(self):
        rows, pins = sites.benchmark("drive")
        p = "engine.core._1787_/D"
        for d in (8000, 8001, 16000, 16001, 30000, 30001):
            menu, = [m for parts, m in sites.groups(rows, {**pins, p: d}) if p in parts]
            self.assertEqual("buf_local" in menu, d <= 8000)
            self.assertEqual("buf_close" in menu, d <= 16000)
            self.assertEqual("buf_near" in menu, d <= 30000)
        broken = pins.copy()
        del broken[p]
        with self.assertRaisesRegex(ValueError, "Different pin sets"):
            sites.groups(rows, broken)

    def test_first_unreachable_choice_on_actual_parent(self):
        rows, pins = sites.benchmark("drive")
        pin = "engine.core._1787_/D"
        self.assertEqual((pins[pin], rows[pin]), (24357, (2166, 351613)))
        self.assertEqual(sum(len(g) for g, _ in sites.groups(rows, pins)), 6051)
        observations = {}
        for g, count in ((2166, 0), (2167, 1), (3000, 1), (4000, 2)):
            missed = {p for group, menu in sites.groups(rows, pins) for p, (h, s) in group.items()
                      if not any(h + gain >= g and s - cost >= g for gain, cost in menu.values())}
            self.assertEqual(len(missed), count)
            observations[g] = missed
        self.assertEqual(observations[2167], {pin})
        self.assertEqual(calibration.selected(rows, True, 3000)[pin], "buf_local")
        self.assertEqual(len(calibration.selected(rows, True, 2166)), 135)
