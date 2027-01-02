import sys
import unittest
from fractions import Fraction
from math import ceil, comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import team_passive as pt


class ContactPrices(unittest.TestCase):
    def test_all_test_pairs(self):
        for q in range(1, 4):
            for h in range(1, q+1):
                data = pt.local(q, h)
                self.assertEqual(data["pairs"], (3**(2*q)+1)**2)
                if h == 1:
                    self.assertEqual(data["cuts"]*q, data["restrictions"])
                self.assertEqual(data["failures"]*q, data["restrictions"]*h)

    def test_existence(self):
        a, b, m = pt.mass([6]*10, 24, mixed=True)
        self.assertEqual(a, Fraction(comb(12, 6), 2**11*comb(24, 6)))
        self.assertEqual((b, m), (Fraction(1, 4**10), 11))
        self.assertEqual(ceil(1/max(a, b)), 298326)
        bound, k, x, m = pt.price(10, 24, 6)
        self.assertEqual((k, m), (5, 11))
        self.assertTrue(0 < x < 1)
        self.assertEqual(ceil(bound), 461608)
        self.assertEqual(ceil(pt.price(10, 24, 6, mixed=False)[0]), 714319)

    def test_adaptation(self):
        for p, q in ((3, 1), (5, 6), (10, 24)):
            self.assertEqual(pt.necessary(p, q, 1, mixed=True), q**p)
            self.assertEqual(pt.necessary(p, q, 1), (q+1)**p-1)
            self.assertEqual(pt.size(p, q, p), p*q)
            for k in range(1, p+1):
                self.assertLessEqual(pt.necessary(p, q, k), pt.size(p, q, k))
                self.assertLessEqual(pt.necessary(p, q, k, mixed=True), pt.size(p, q, k))
        self.assertEqual(pt.size(10, 24, 1), 95367431640624)
        self.assertEqual(pt.necessary(10, 24, 2, mixed=True), 1023715)
        self.assertEqual(pt.necessary(10, 24, 2), 13810679)


if __name__ == "__main__":
    unittest.main()
