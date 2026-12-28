"""Fractional mixed derates, changing critical paths and exact negative controls."""
from fractions import Fraction
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_crossing as c


class Crossing(unittest.TestCase):
    def test_signed_register_checks_change_scale_but_stock_interface_waits(self):
        common = "graph\t2\t4\t200\t1\nl\t1\tx\t0\t40\n"
        rows = ("c\t0\t1\t190\t315\na\t1\t2\t380\t420\n"
                "e\t2\tr/D\t1\t1\t-1\t7\ne\t3\to\t0\t0\t-40\t40\n")
        self.assertEqual(c.scale(common + rows, 0, 1), common + rows)
        self.assertEqual(c.scale(common + rows, 2, 3), common +
                         "c\t0\t1\t566\t951\na\t1\t2\t1132\t1268\n"
                         "e\t2\tr/D\t1\t1\t-3\t21\ne\t3\to\t0\t0\t-40\t40\n")
        for n, d in ((-1, 1), (2, 1), (0, 0)):
            with self.assertRaises(ValueError):
                c.scale(rows, n, d)
        for bad in ("191", "380", "-95"):
            with self.assertRaises(ValueError):
                c.scale(rows.replace("190", bad), 0, 1)

    @staticmethod
    def replay(groups):
        def read(t):
            return {i: min(start*t.denominator - loss*t.numerator for start, loss in paths)
                    for i, paths in enumerate(groups)}
        return c.locate(read, range(len(groups)))

    def test_chord_misses_the_first_failure_when_another_path_takes_over(self):
        self.assertEqual(self.replay([[(4, 4), (5, 6)]]), Fraction(5, 6))
        self.assertEqual(self.replay([[(4, 4), (5, 6)], [(9, 11)]]), Fraction(9, 11))
        # Two unequal slopes sharing a zero, and a third path that never fails.
        self.assertEqual(self.replay([[(1, 3), (3, 9), (2, 0)]]), Fraction(1, 3))
        for rows in ([(0, 4)], [(1, 1)], [(1, 0)]):
            with self.assertRaises(ValueError):
                self.replay([rows])

    def test_compare_to_all_individual_path_roots(self):
        rng = random.Random(8751)
        for _ in range(150):
            groups = [[(rng.randint(1, 2000), rng.randint(-100, 2300))
                       for _ in range(8)] for _ in range(3)]
            groups[0].append((25, 29))
            exact = min(Fraction(s, k) for paths in groups for s, k in paths if s < k)
            self.assertEqual(self.replay(groups), exact)

    def test_validate_slopes_after_rescaling_fractional_times(self):
        def row(v):
            return {"path": (v, "d", "q")}
        data = {Fraction(0): row(4), Fraction(1, 2): row(4), Fraction(1): row(-1)}
        c.check_slopes(data)
        data[Fraction(1, 2)] = row(3)
        c.check_slopes(data)
        with self.assertRaises(ValueError):
            c.check_slopes(data | {Fraction(1, 2): row(2)})
        with self.assertRaises(ValueError):
            c.check_slopes(data | {Fraction(1, 2): {}})

    def test_redistribute_earlier_parent_arrival_without_double_charge(self):
        records = c.mix.parse(c.nets.benchmark("guard"))
        samples = c.slots.benchmark()
        for name, (same, offset, guard, setup) in c.TESTS.items():
            projected = c.region.translate(records, samples, same, offset, 100000)
            for rate in (5, 6):
                original = c.fixed(records, samples, rate)
                prices = c.charges(samples, name)
                self.assertEqual(len(prices), 42 if setup else 84)
                self.assertEqual(c.debited(original, prices, 1),
                                 {key: projected[rate, *key][0] - guard*c.tb.PS for key in prices})
