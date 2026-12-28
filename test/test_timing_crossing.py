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

    def test_skew_crossing_exceeds_the_chord_on_the_physical_graph(self):
        measured = c.benchmark("skew", fast=True)
        self.assertEqual(measured["row"], measured["later"])
        self.assertEqual(measured["row-zero"], measured["later-zero"])
        row = measured["row"]
        root = Fraction(row["numerator"], row["denominator"])
        self.assertEqual(root, Fraction(15718665, 784090907))
        self.assertEqual(row["target"], "engine.frontend._0919_/D@1")
        self.assertEqual(measured["row-zero"]["target"], "engine.frontend._0802_/D@1")
        records, slots = c.mix.parse(c.nets.benchmark("skew")), c.slots.benchmark()
        first, last = [c.debited(c.fixed(records, slots, r), c.charges(slots, "row"), 1)
                       for r in (5, 6)]
        chord = min(Fraction(first[k], first[k] - last[k]) for k in first if last[k] < 0)
        self.assertEqual(chord, Fraction(15718665, 1056625777))
        self.assertLess(chord, Fraction(2, 100))
        self.assertGreater(root, Fraction(2, 100))

    def test_guard_crossings_and_controlling_paths(self):
        result = c.benchmark("guard", fast=True)
        self.assertEqual(set(result), set(c.TESTS))
        for name, (n, d) in {"row": (540075105, 2119305679), "later": (272383165, 772367227),
                             "row-zero": (640075105, 2119305679), "later-zero": (372383165, 772367227),
                             "setup": (9929042485, 20084171683)}.items():
            self.assertEqual((result[name]["numerator"], result[name]["denominator"]), (n, d))
        self.assertEqual(result["row"]["launch"], "rst_n")
        self.assertEqual(result["later"]["launch"], "engine.frontend._1413_/Q")
        self.assertEqual(result["setup"]["target"], "engine.frontend._1102_/D@1")

    def test_damage_to_the_root_witness_or_graph_sample_is_detected(self):
        raw = (c.tc.ROOT / "test/fixtures/streaming-8x4-timing/guard-crossing.tsv").read_text()
        records, samples = c.mix.parse(c.nets.benchmark("guard")), c.slots.benchmark()
        head, rest = raw.split("\n", 1)
        fields = head.split("\t")
        for idx, value in ((1, "0"), (1, str(int(fields[1])+1)), (4, "other"),
                           (7, str(-10**50)), (8, "wrong/D@0"), (9, "other")):
            row = fields.copy()
            row[idx] = value
            with self.assertRaises(ValueError):
                c.parse("\t".join(row) + "\n" + rest, records, samples)
        for bad in (rest, head + "\n" + raw):
            with self.assertRaises(ValueError):
                c.parse(bad, records, samples)
        data = c.parse(raw, records, samples)
        _, table = data["row"]
        k = c.tc.PVT[0], "rst_n", "register", 0
        a, b, d = table[k]
        table[k] = a + 1, b, d
        with self.assertRaisesRegex(ValueError, "Not the first zero"):
            c.analyze(data, records, samples, True)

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
