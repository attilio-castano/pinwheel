import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import five


class Five(unittest.TestCase):
    def test_one_charge(self):
        five.check_pair()
        prices = five.Prices()
        self.assertEqual(len(five.shortest(prices)), len(five.PAIRS))
        self.assertTrue(five.decision(prices, *five.PATTERNS["pair"]).found)

    def test_triple(self):
        report = five.decision(five.Prices(), *five.PATTERNS["triple"])
        self.assertFalse(report.found)
        self.assertEqual(report.permutations, 6)

    def test_rows_fix_a_monotone_decision(self):
        for n, terms in five.PATTERNS.values():
            rows, high = five.levels(n, terms)
            self.assertEqual((rows[0], rows[-1]), (0, (1 << n)-1))
            for absent in range(1 << n):
                enough = any(absent & e == 0 for e in terms)
                witnesses = [a for a, result in zip(rows, high, strict=True) if result == enough]
                # With more absent requests the price can only fall.
                self.assertTrue(any(a & absent == (absent if enough else a) for a in witnesses))
            for p in five.symmetries(n, rows, high):
                self.assertEqual((p[0], p[-1]), (0, len(p)-1))
                masks = set(five.columns(n, rows))
                self.assertEqual({tuple(v[i] for i in p) for v in masks}, masks)

    def test_all_three_input_columns(self):
        # Exhaust every truth table and retain exactly those which combine
        # omissions by intersection and voltage by AND.
        rows = tuple(range(8))
        compatible = set()
        for v in product((0, 1), repeat=len(rows)):
            if all(v[i & j] == v[i] & v[j] for i, j in product(rows, repeat=2)):
                compatible.add(v)
        self.assertEqual(compatible, set(five.columns(3, rows)))


if __name__ == "__main__":
    unittest.main()
