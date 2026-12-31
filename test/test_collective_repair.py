import sys
import unittest
from itertools import product
from math import lcm
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import repair
from collective.repair_search import comparison
from collective.sample_line import predict


def all_repairs(word):
    for choices in product("01", repeat=word.count("0")):
        seq = iter(choices)
        yield "".join("1" if b == "1" else next(seq) for b in word), choices.count("1")


def aligned(word, k):
    return all(i % k == j % k for j, i in enumerate(t for t, b in enumerate(word) if b == "0"))


class Prices(unittest.TestCase):
    def test_repairs(self):
        for n in range(9):
            for bits in product("01", repeat=n):
                w = "".join(bits)
                choices = list(all_repairs(w))
                for k in (1, 2, 3, 4, 6):
                    best = min(loss for v, loss in choices if aligned(v, k))
                    self.assertEqual(repair.loss(w, k), best)
                    self.assertEqual(best == 0, repair.divisor(w) % k == 0)
                both = min(loss for v, loss in choices if aligned(v, 2) and aligned(v, 3))
                self.assertEqual(repair.loss(w, 6), both)

    def test_joint_search(self):
        for k, d in ((2, 3), (3, 5), (4, 6), (6, 9), (6, 4), (1, 3), (2, 2), (1, 1)):
            comparison(k, d, 3)
            for a, b in product(range(4), repeat=2):
                cost, word = repair.solve((k, d), (a, b))
                self.assertEqual(cost, repair.maximum(k, d, a, b))
                self.assertLessEqual(repair.loss(word, k), a)
                self.assertLessEqual(repair.loss(word, d), b)
                self.assertEqual(repair.loss(word, lcm(k, d)), cost)

    def test_other_periods(self):
        for periods, caps in (((3, 4, 5), (1, 1, 1)), ((2, 3, 5, 7), (2, 1, 1, 1)),
                              ((3, 4, 6, 8), (3, 2, 1, 2)), ((6, 8, 9), (1, 1, 2))):
            best, w = repair.solve(periods, caps)
            for d, b in zip(periods, caps, strict=True):
                self.assertLessEqual(repair.loss(w, d), b)
            self.assertEqual(repair.loss(w, lcm(*periods)), best)

    def test_subsets(self):
        for periods, price in (((7, 8), 57), ((3, 4, 5), 121)):
            period = lcm(*periods)
            w = repair.independent(periods, [1]*len(periods))
            self.assertEqual(w.count("0"), price)
            self.assertEqual(repair.loss(w, period), price)
            close = repair.grants(len(w), (1, *range(len(w)-price+1, len(w))))
            for v, p in ((w, price), (close, 1)):
                for d in periods:
                    self.assertEqual(repair.loss(v, d), 1)
                self.assertEqual(repair.loss(v, period), p)
        for w, cost in zip(repair.two_blocks(7, 8), (1, 57), strict=True):
            self.assertEqual([repair.loss(w, k) for k in (7, 8, 56)], [1, 1, cost])

    def test_extreme(self):
        for a, b in ((0, 1), (1, 0), (5, 3), (1, 1), (2, 5)):
            for k, d in ((4, 6), (6, 10), (9, 12), (8, 7), (3, 2), (27, 36), (60, 64)):
                w = repair.extremal(k, d, a, b)
                self.assertEqual((repair.loss(w, k), repair.loss(w, d)), (a, b))
                self.assertEqual(repair.loss(w, lcm(k, d)), repair.maximum(k, d, a, b))

    def test_timing(self):
        for w in (*repair.two_blocks(7, 8), repair.independent((3, 4, 5), (1, 1, 1))):
            ks = (1, 3, 4, 5, 7, 8, 56, 60, 64)
            credits = tuple((len(w)+d-1)//d for d in ks)
            for lag in (0, 1):
                result = predict((w,), (lag,), tuple(4*d for d in ks), credits, 4*len(w)+256)
                for d, n, t in zip(ks, credits, result.relative, strict=True):
                    heard = (t-lag)//4 + len(w) - d*n
                    self.assertEqual(w.count("0")-heard, repair.loss(w, d))
