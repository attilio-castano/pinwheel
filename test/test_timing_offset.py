"""Extremal launch offsets with differently priced private register delays."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_offset as off


class Offset(unittest.TestCase):
    def test_exhaustive_integer_delay_choices(self):
        rows = {"a": (-12, 19), "b": (-8, 13), "c": (25, 0)}
        for k, key in enumerate(("equal", "double", "triple"), 1):
            for d in range(-20, 15):
                ok = all(any(h + d + gain >= 0 and cost >= k * gain
                             for gain in range(s + 1) for cost in range(s + 1))
                         for h, s in rows.values())
                self.assertEqual(ok, off.thresholds(rows)[key][0] <= d)
        self.assertEqual(off.thresholds({"a": (-5, 5)})["double"][0], 3)
        self.assertEqual(off.thresholds({"a": (1, 5)})["equal"][0], -6)
        with self.assertRaisesRegex(ValueError, "Negative setup"):
            off.thresholds({"a": (4, -1)})

    def test_one_cell_cannot_be_assembled_from_two_prices(self):
        for cost in (0, 179999, 180000, 240000, 950000, 1100000):
            rows = {"a": (-191000, cost), "b": (0, 0)}
            d, _ = off.thresholds(rows)["menu"]
            for shift in (d - 1, d, d + 1):
                self.assertEqual(all(any(h + shift + a >= 0 and b <= s for a, b in off.MENU.values())
                                     for h, s in rows.values()), d <= shift)

    def test_shared_reset_can_bind_in_different_corners(self):
        self.assertEqual(off.reset_bounds([(-45, 90), (7, 14)]), (-45, 14))
        with self.assertRaisesRegex(ValueError, "Reset setup"):
            off.reset_bounds([(200, -1)])
        for d in (-1, 2001):
            with self.assertRaisesRegex(ValueError, "launch budget"):
                off.summary(({}, [], 2000), d, fast=True)


class ChipOffset(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.points, cls.reset, cls.last = off.benchmark("skew")
        cls.fixed = off.sh.benchmark("skew", True)
        cls.samples = off.slots.benchmark()
        cls.records = off.mix.parse(off.nets.benchmark("skew"))

    def test_each_projection_matches_the_charged_window(self):
        charged = off.region.translate(self.records, self.samples, False, 0, 100000)
        raw = off.region.translate(self.records, self.samples, False, 139314, 100000)
        correction, by_class, _ = off.project(self.samples, self.records)
        for (pvt, src, dst), (h, s) in by_class.items():
            key = 5, pvt, src, dst
            extra = correction[pvt, src, dst]
            orig = self.records[key + (0,)][0]
            self.assertEqual((orig + extra) // off.tg.FS - 1000, h)
            self.assertEqual(s, self.records[key + (1,)][0] // off.tg.FS - 1000)
            # Positive phases may never mask a separate zero-minimum macro check.
            for d, case in ((0, charged), (139314, raw)):
                macro = orig - off.region.charge(self.samples, pvt, src)
                self.assertEqual(min(orig + extra + d * off.tg.FS, macro), case[key + (0,)][0])
        self.assertEqual(min(h for h, _ in self.points.values()), off.mix.limits(charged, 5)[0][0] // off.tg.FS - 1000)
        self.assertTrue(all(self.fixed[p][1] == s for p, (_, s) in self.points.items()))

    def test_no_omitted_pin_crossed_output_or_extra_setup_room(self):
        points = {**self.fixed, **self.points}
        _, by_class, _ = off.project(self.samples, self.records)
        p = next(iter(self.points))
        out = next(q for q in points if q not in self.points)
        for damaged in ({q: x for q, x in points.items() if q != p},
                        {**points, p: (points[p][0], points[p][1] + 1)},
                        {**points, out: (-1, points[out][1])}):
            with self.assertRaises(ValueError):
                off.verify(damaged, self.fixed, by_class)

    def test_guard_improves_hold_but_leaves_less_setup_for_private_edits(self):
        pins, reset, last = off.benchmark("guard")
        self.assertEqual((len(pins), last), (6039, 2297450))
        self.assertEqual(off.reset_bounds(reset), (-137600, 86717))
        limits = off.thresholds(pins)
        self.assertEqual(limits["unchanged"], (137600, "engine.core._4366_/D"))
        pin = "engine.core._2914_/D"
        self.assertEqual(pins[pin], (-106453, 108646))
        for key, d in (("menu", 106453), ("equal", -2193), ("double", 52130), ("triple", 70238)):
            self.assertEqual(limits[key], (d, pin))
        self.assertEqual(sum(h < 0 for h, _ in pins.values()), 839)
        self.assertEqual(sum(h < -106453 for h, _ in pins.values()), 132)
        self.assertEqual(sum(h + s // 2 < 0 for h, s in pins.values()), 4)
        self.assertEqual(sum(not any(h + e >= 0 and s >= cost for e, cost in off.MENU.values())
                             for h, s in pins.values()), 16)

    def test_cross_row_extrema(self):
        self.assertEqual((len(self.points), self.last), (6039, 2297450))
        self.assertEqual(off.reset_bounds(self.reset), (-139314, 114518))
        limits = off.thresholds(self.points)
        self.assertEqual(limits["unchanged"], (139314, "engine.core._2587_/D"))
        pin = "engine.core._2914_/D"
        self.assertEqual(self.points[pin], (-106953, 136446))
        for key, x in (("menu", 106953), ("equal", -29493), ("double", 38730), ("triple", 61471)):
            self.assertEqual(limits[key], (x, pin))
        self.assertEqual(sum(h < 0 for h, _ in self.points.values()), 847)
        self.assertEqual(sum(h + s // 2 < 0 for h, s in self.points.values()), 2)
        self.assertEqual(sum(not any(h + e >= 0 and s >= cost for e, cost in off.MENU.values())
                             for h, s in self.points.values()), 13)
