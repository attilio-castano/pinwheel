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

    def test_wide_calibration_has_39_paired_changes_and_one_specific_tandem_site(self):
        pin = "engine.frontend._1102_/D"
        before, after = {pin: (-2602, 187830)}, {pin: (1, 2)}
        head = "\t".join(["pin", "option", "nm", *cal.WIDE_CONDITIONS])
        row = pin + "\tbuf_tandem\t4383" + "\t-2602,187830,1,2" * 39
        text = head + "\n" + row
        self.assertEqual(len(cal.parse(text, before, after, True)[pin][-1]), 39)
        with self.assertRaises(ValueError):
            cal.parse(text, before, after)
        for bad in (text.replace("4383", "8001"), text.replace("itf-MAX", "MAX"), text.rsplit("\t", 1)[0]):
            with self.assertRaises(ValueError):
                cal.parse(bad, before, after, True)
        with self.assertRaises(ValueError):
            cal.parse(text.replace(pin, "t/D"), {"t/D": before[pin]}, {"t/D": after[pin]}, True)

    def test_guarded_route_passes_even_though_no_single_buffer_price_fits(self):
        a = cal.sh.benchmark("drive", True, row=True)
        b = cal.sh.benchmark("guard", True, row=True)
        src = cal.tc.ROOT / "test/fixtures/streaming-8x4-timing/guard-calibration.tsv"
        rows = cal.parse(src.read_text(), a, b, True, 2166)
        self.assertEqual(len(rows), 135)
        self.assertEqual(min((h, pin) for pin, (h, _) in b.items()), (2166, "engine.core._1787_/D"))
        self.assertEqual(min((s, pin) for pin, (_, s) in b.items()), (7654, "engine.frontend._1102_/D"))
        ordinary = [p for p, (cell, _, _) in rows.items() if cell == "buf_1"]
        pairs = [case for pin in ordinary for case in rows[pin][2]]
        self.assertEqual(len(pairs), 124 * 39)
        self.assertEqual(cal.peak(cal.limits(pairs)), -30323)
        self.assertEqual(min(cal.peak(cal.limits(samples)) for _, _, samples in rows.values()), 7422)
        self.assertEqual({pin for pin, (op, _, series) in rows.items()
                          if cal.limits(series)[2] > cal.tm.TANDEM[op][1]},
                         {"engine.core._1076_/D", "engine.frontend._1102_/D"})

    def test_both_resistance_tables_match_the_wider_route_plan(self):
        before = cal.sh.benchmark("drive", True)
        after = cal.sh.benchmark("shield", True)
        plan = cal.selected(before, True)
        original = cal.selected(cal.sh.benchmark("drive"))
        pin = "engine.frontend._1102_/D"
        self.assertEqual((len(plan), plan[pin]), (65, "buf_tandem"))
        self.assertEqual((before[pin], after[pin]), ((-2602, 187830), (-3324, 158147)))
        self.assertEqual(cal.selected(before)[pin], "none")
        self.assertEqual(cal.selected(after, True)[pin], "none")
        self.assertEqual(set(plan) - original.keys(), {p for p, (h, _) in after.items() if h < 0})
        self.assertEqual({p for p, c in original.items() if plan[p] != c},
                         {"engine.frontend._0822_/D", "engine.frontend._0397_/D"})
        fixed = {p: min(h + x, s - y) for p, (h, s) in before.items() if p.endswith("/D")
                 for x, y in [cal.tm.TANDEM[plan.get(p, "keep")]]}
        self.assertEqual(min(fixed.values()), 156)
        self.assertEqual(min(fixed[p] for p in plan), 2527)
        self.assertEqual(sum(value < 7830 for value in fixed.values()), 612)

    def test_common_guard_affects_both_prices_without_reducing_the_baseline(self):
        rows = {"a": (0, 503000), "b": (3000, 2999), "c": (0, 242999), "d": (3000, 3000)}
        self.assertEqual(cal.selected(rows, True, 3000), {"a": "buf_close", "b": "none", "c": "buf_tandem"})
        self.assertEqual(cal.selected(rows, True), {})
        for bad in (-1, True, 0.1):
            with self.assertRaisesRegex(ValueError, "Invalid common"):
                cal.selected(rows, True, bad)
            with self.assertRaisesRegex(ValueError, "Extra reserve"):
                cal.sh.selection(None, None, None, False, extra=bad)

    def test_last_compatible_word_price_and_larger_row_plan(self):
        rows = cal.sh.benchmark("drive", True, row=True)
        old, new = (cal.selected(rows, True, g) for g in (0, 3000))
        self.assertEqual((len(old), len(new), len(new.keys() - old.keys())), (85, 175, 90))
        self.assertEqual([(p, k, new[p]) for p, k in old.items() if new[p] != k],
                         [("engine.frontend._1432_/D", "buf_1", "dlygate4sd1_1")])
        word = cal.tr.relocate.WORD
        self.assertEqual([cal.selected(rows, True, g)[word] for g in (3028, 3029)],
                         ["buf_bus8", "buf_tandem"])

    def test_wider_choices_cannot_improve_either_bound(self):
        baseline = {"r/D": (1, 3)}
        cal.sh.no_improvement(baseline, {"r/D": (-2, 3)})
        for bad in ({}, {"r/D": (2, 1)}, {"r/D": (-1, 4)}):
            with self.assertRaises(ValueError):
                cal.sh.no_improvement(baseline, bad)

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
