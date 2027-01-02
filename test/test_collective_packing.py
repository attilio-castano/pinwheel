import sys
import unittest
from collections import Counter
from itertools import product
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import packing, packing_search, repair


class Packing(unittest.TestCase):
    def test_mixed(self):
        for periods, expected, count in (((2, 3, 5), (15, 10, 6), 2),
                                         ((3, 4, 5), (40, 45, 36), 3)):
            self.assertEqual(packing.weights(periods), expected)
            rows = packing.bins(periods, (1, 1, 1))
            self.assertEqual(len(rows), count)
            self.assertEqual(Counter(d for row in rows for d in row), Counter(periods))
            word = packing.emit(periods, (1, 1, 1))
            self.assertEqual(len(word), count*lcm(*periods))
            self.assertEqual(repair.loss(word, lcm(*periods)), sum(expected))
            self.assertEqual([repair.loss(word, d) for d in periods], [1]*3)

    def test_coprime_pairs(self):
        for k, d in ((2, 3), (5, 6), (7, 8), (9, 4), (8, 15)):
            period = k*d
            x, y = ((period-1)//e for e in packing.weights((k, d)))
            for a, b in product(range(9), repeat=2):
                word = packing.pair(k, d, a, b)
                frames = (a+x-1)//x + (b+y-1)//y
                self.assertEqual(len(word), period*frames)
                self.assertEqual((repair.loss(word, k), repair.loss(word, d)), (a, b))
                self.assertEqual(repair.loss(word, period), repair.maximum(k, d, a, b))

    def test_shared_factor(self):
        for k, d in ((6, 10), (10, 12), (9, 6), (20, 8)):
            for a, b in product(range(12), repeat=2):
                word = packing.pair(k, d, a, b)
                self.assertEqual((repair.loss(word, k), repair.loss(word, d)), (a, b))
                self.assertEqual(repair.loss(word, lcm(k, d)), repair.maximum(k, d, a, b))
        self.assertEqual(len(packing.pair(10, 12, 10, 1)), 193)
        self.assertEqual(len(repair.extremal(10, 12, 10, 1)), 373)

    def test_unaligned(self):
        word = packing.pair(10, 12, 10, 1)
        self.assertEqual(repair.loss(word+"0", 10), 11)
        self.assertEqual(repair.loss(word+"0", 12), 1)
        seen, _, tests, _, _ = packing_search.comparison((4, 6), 3, 500_000)
        self.assertGreater(seen, tests)
        self.assertEqual(tests, 16)

    def test_invalid(self):
        for periods, caps in (((2, 4), (0, 0)), ((2, 3), (1,)), ((2, 3), (1, -1)),
                              ((3,), (0,)), ((2, 3), (2000, 2000)), ((2, 1), (0, 0))):
            with self.assertRaises(RuntimeError):
                packing.bins(periods, caps)
