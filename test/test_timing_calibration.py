from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_calibration as cal


class Calibration(unittest.TestCase):
    def test_positive_chip_margins_do_not_imply_one_safe_price(self):
        a = (-3, 5, 6, 1)
        b = (0, 7, 2, 2)
        self.assertEqual(cal.limits([a, b]), (3, 2, 5, 5))
        self.assertGreaterEqual(min(cal.peak(cal.limits([x])) for x in (a, b)), 0)
        self.assertEqual(cal.peak(cal.limits([a, b])), -1)

    def test_compare_signed_limits_to_all_integer_prices(self):
        candidates = list(product((-2, 0, 2), repeat=4))
        for x in candidates:
            for y in [(1, 0, -1, 0), (0, 1, 2, 2), (-2, 2, 0, 0)]:
                def fits(g, lo, hi):
                    return all(g <= a + lo <= c and g <= b - hi <= d for a, b, c, d in (x, y))
                n = cal.peak(cal.limits([x, y]))
                for g in (n, n + 1):
                    self.assertEqual(any(fits(g, lo, hi) for lo, hi in product(range(-4, 5), repeat=2)), g == n)

    def test_samples_match_both_joint_summaries_and_the_plan(self):
        prior = {"p/D": (-1, 253000), "r/D": (1, 1)}
        later = {"p/D": (20, 1), "r/D": (1, -1)}
        head = "\t".join(["pin", "option", "nm", *cal.CONDITIONS])
        record = "p/D\tbuf_bus8\t8000" + "\t-1,253000,20,1" * 21
        text = head + "\n" + record
        self.assertEqual(len(cal.parse(text, prior, later)["p/D"][-1]), 21)
        for bad in (text.replace("8000", "8001"), text.replace("buf_bus8", "buf_1"),
                    text.replace("20,1", "19,1", 1), text + "\n" + record,
                    text.rsplit("\t", 1)[0], text.replace(cal.CONDITIONS[0], cal.CONDITIONS[1])):
            with self.assertRaises(ValueError):
                cal.parse(bad, prior, later)

    def test_drive_fixed_choices_and_reselection_are_distinct(self):
        before = cal.sh.benchmark("drive")
        fixed = cal.selected(before)
        self.assertEqual(len(fixed), 42)
        margins = []
        changes = []
        for p, (h, s) in before.items():
            cell = fixed.get(p, "keep")
            x, y = cal.tm.BUS[cell]
            margins.append((min(x + h, s - y), p))
            other = next(k for k, (u, v) in cal.tm.BUS.items() if u + h >= 731 and s - v >= 731)
            if other != cell:
                changes.append((p, cell, other))
        self.assertEqual(min(margins), (212, "engine.core._0653_/D"))
        self.assertEqual(len(changes), 9)
        self.assertIn(("engine.frontend._0822_/D", "buf_1", "dlygate4sd1_1"), changes)
