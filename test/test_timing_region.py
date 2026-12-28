"""Per-channel controls for the wider fixed-delay envelope on the routed macro."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_region as region
import timing_networks as both
import timing_shield as sh


class ProjectedRow(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.samples = region.slots.benchmark()
        cls.rows = region.mix.parse(both.benchmark("widen"))

    def test_complete_launch_adjustment_on_both_extractions(self):
        for same, lo in ((True, -175736470), (False, -14475736470)):
            early = region.translate(self.rows, self.samples, same, 0, 100000)
            h, s = region.mix.limits(early, 5)
            self.assertEqual((h[0], h[2], h[3]), (lo, "engine.core._3938_/D@0", "rst_n"))
            self.assertEqual(s, region.mix.limits(self.rows, 5)[1])
            for key, item in self.rows.items():
                if key[-1] or key[2] in ("internal", "ena"):
                    self.assertEqual(early[key], item)
                self.assertEqual(item[1] - item[0], early[key][1] - early[key][0])
                self.assertLessEqual(early[key][0], item[0])
            later = region.translate(self.rows, self.samples, same, 250000, 100000)
            self.assertEqual(region.mix.limits(later, 5), region.mix.limits(self.rows, 5))

    def test_upper_end_is_exact_and_enable_is_fixed(self):
        pvt = region.tc.PVT[0]
        for same, upper in ((True, 2433500), (False, 2297450)):
            region.translate(self.rows, self.samples, same, upper, 100000)
            with self.assertRaises(ValueError):
                region.translate(self.rows, self.samples, same, upper+1, 100000)
            with self.assertRaises(ValueError):
                region.translate(self.rows, self.samples, same, 0, -1)
        self.assertEqual(region.charge(self.samples, pvt, "ena"), 0)
        self.assertEqual(region.charge(self.samples, pvt, "internal"), 0)

    def test_screen_requires_two_extractions_and_all_three_partitions(self):
        with self.assertRaises(ValueError):
            sh.selection(None, None, None, False, bus=True, row=True)
        with self.assertRaises(ValueError):
            region.screen({}, {}, self.rows)
        empty = dict.fromkeys(region.tc.PVT, {})
        bad = dict.fromkeys(region.tc.PVT, ("", {("rst_n", "register"): (0, 0)}))
        with self.assertRaisesRegex(ValueError, "Different vacant reference"):
            region.screen(empty, bad, self.rows)

    def test_extra_two_ps_cost_and_alignment(self):
        h, _ = region.mix.limits(region.translate(self.rows, self.samples, True, 0, region.ADVANCE), 5)
        self.assertEqual(h[0], -375736470)
        later = region.translate(self.rows, self.samples, False, 2200000, 0)
        for key, (value, *_) in later.items():
            _, pvt, src, dst, mode = key
            if not mode:
                self.assertLessEqual(value, self.rows[key][0] - region.charge(self.samples, pvt, src))


if __name__ == "__main__":
    unittest.main()
