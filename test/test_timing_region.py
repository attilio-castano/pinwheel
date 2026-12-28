"""Per-channel controls for the wider fixed-delay envelope on the routed macro."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_region as region
import timing_calibration as cal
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

    def test_exact_joint_window_and_neighbouring_femtoseconds(self):
        for rate in (5, 6):
            macro, channels = region.inputs(self.rows, self.samples, rate)
            self.assertEqual(len(macro), 42)
            self.assertEqual(sum(len(row) for _, row in channels.values()), 30)
            for same, lo, hi in ((True, 275736470, 243350000000), (False, 14575736470, 229745000000)):
                bounds = region.limits(self.samples, same, macro, channels)
                pair = region.window(bounds)
                if rate == 5:
                    self.assertEqual(pair, (lo, hi))
                    self.assertIsNone(region.window(bounds, guard=2))
                    self.assertIsNone(region.window(bounds, period=19887))
                    self.assertIsNone(region.window(bounds, jitter=2000))
                else:
                    self.assertIsNone(pair)
                for value in (0, lo // region.tg.FS, lo // region.tg.FS + 1, hi // region.tg.FS):
                    rows = region.translate(self.rows, self.samples, same, value, 100000)
                    h, s = region.mix.limits(rows, rate)
                    inside = pair is not None and pair[0] <= value * region.tg.FS <= pair[1]
                    self.assertEqual(min(h[0], s[0]) >= region.tb.PS, inside)
        for invalid in ({"period": 0}, {"guard": -1}, {"jitter": -1}, {"uncertainty": -1}):
            with self.assertRaises(ValueError):
                region.window(bounds, **invalid)
        with self.assertRaises(ValueError):
            region.slots.channel_program(self.samples, {}, False, 0, 0)
        with self.assertRaises(ValueError):
            region.slots.channel_program(self.samples, channels, True, 0, 0, 0)

    def test_measured_row_adds_twenty_buffers_including_a_private_core_branch(self):
        original = sh.benchmark("drive", True)
        revised = sh.benchmark("drive", True, row=True)
        self.assertEqual(sum(revised[k] != v for k, v in original.items()), 251)
        before, after = (cal.selected(points, True) for points in (original, revised))
        self.assertLess(before.items(), after.items())
        self.assertEqual((len(before), len(after)), (65, 85))
        tight = sh.tr.relocate.WORD
        self.assertEqual((after[tight], revised[tight]), ("buf_bus8", (-3110, 243028)))
        self.assertEqual([p for p in after.keys() - before.keys() if after[p] != "buf_1"], [tight])
        with self.assertRaises(ValueError):
            sh.benchmark("drive", row=True)

    def test_row_plan_covers_the_residuals_on_the_second_route(self):
        base = cal.selected(sh.benchmark("drive", True), True)
        extra = cal.selected(sh.benchmark("drive", True, row=True), True).keys() - base.keys()
        updated = sh.benchmark("widen", True, row=True)
        remaining = cal.selected(updated, True)
        self.assertEqual((len(remaining), extra - remaining.keys()), (19, {"engine.core._2575_/D"}))
        self.assertTrue(remaining.keys() < extra)
        pin = sh.tr.relocate.WORD
        # This apparent cheaper choice is for a different register bank.
        self.assertEqual((remaining[pin], updated[pin]), ("buf_tandem", (-3351, 237960)))
        with self.assertRaises(ValueError):
            sh.tr.bus_cells(remaining, {}, {"edits": []}, word=True)

    def test_site_limited_repair_distinguishes_row_from_all_locations(self):
        fixed = region.mix.parse(both.benchmark("guard"))
        chip, ports = region.inputs(fixed, self.samples, 5)
        for same, interval in ((True, (-540075105, 243350000000)), (False, (13759924895, 229745000000))):
            b = region.limits(self.samples, same, chip, ports)
            self.assertEqual(region.window(b), interval)
            moved = region.translate(fixed, self.samples, same, 0, 100000)
            h, s = region.mix.limits(moved, 5)
            self.assertEqual((h[0], s[0]), ((372383165 if same else -13659924895), 8771770330))
            self.assertEqual(h[3], "engine.frontend._1413_/Q" if same else "rst_n")
            self.assertEqual(s[3], "rst_n")
            changed = region.limits(self.samples, same, *region.inputs(fixed, self.samples, 6))
            self.assertIsNone(region.window(changed, guard=0))
        # The unrounded mixed hold minimum lies between 3 and 4 ps.
        row = region.limits(self.samples, True, chip, ports)
        self.assertIsNotNone(region.window(row, guard=3))
        self.assertIsNone(region.window(row, guard=4))

    def test_repair_moves_the_limiting_path_out_of_reset(self):
        fixed = region.mix.parse(both.benchmark("skew"))
        table, ports = region.inputs(fixed, self.samples, 5)
        for same, lo in ((True, -368606035), (False, 13931393965)):
            b = region.limits(self.samples, same, table, ports)
            self.assertEqual(region.window(b)[0], lo)
            changed = region.translate(fixed, self.samples, same, 0, 100000)
            h, s = region.mix.limits(changed, 5)
            self.assertEqual(s[0], 11231688380)
            if same:
                self.assertEqual((h[0], h[2], h[3]), (115718665, "engine.frontend._0919_/D@1",
                                                     "engine.frontend._1287_/Q"))
                at_reset = min(v[0] for k, v in changed.items() if k[0] == 5 and k[2] == "rst_n" and k[4] == 0)
                self.assertEqual(at_reset, 468606035)
                self.assertIsNotNone(region.window(b, jitter=103))
                self.assertLessEqual(region.window(b, jitter=103)[0], 0)
                self.assertGreater(region.window(b, jitter=104)[0], 0)
            else:
                self.assertEqual((h[0], h[2], h[3]), (-13831393965, "engine.core._2587_/D@0", "rst_n"))
            self.assertIsNone(region.window(b, guard=2))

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
