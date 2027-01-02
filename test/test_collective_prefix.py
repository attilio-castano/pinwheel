"""An ordinary single-speaker protocol, with all local work free."""
from itertools import product
from math import comb
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.compatibility import Roles
from collective.final_pins import distributed
from collective.final_veto import cold, offers
from collective.prefix import decode, encode, intervals, pack, unpack, worst


class Prefix(unittest.TestCase):
    def test_canonical(self):
        for m in (1, 2, 3, 4, 5, 9, 15, 31):
            for k in range(1, 9):
                for weight, _, _, size in intervals(m, k):
                    self.assertEqual(size, comb(k, weight))
                words = list(product((False, True), repeat=k))
                codes = sorted(pack(m, word) for word in words)
                self.assertTrue(all(not b.startswith(a) for a, b in zip(codes, codes[1:])))
                for word in words:
                    stream = iter(pack(m, word)+"110")
                    self.assertEqual(unpack(m, k, stream), word)
                    self.assertEqual("".join(stream), "110")

    def test_zero_error(self):
        for r, k in ((2, 3), (3, 2), (4, 1), (5, 1)):
            observed = set()
            rows = ["".join(x) for x in product("012", repeat=k)]
            for xs in product(rows, repeat=r):
                c = Roles(xs)
                s = encode(c)
                self.assertEqual(decode(r, k, s), (offers(c), c.answer()))
                observed.add(s)
            self.assertEqual(max(map(len, observed)), worst(r, k))
            order = sorted(observed)
            self.assertTrue(all(not b.startswith(a) for a, b in zip(order, order[1:])))

    def test_large_case(self):
        k = 4096
        self.assertEqual(worst(31, k), 20537)
        self.assertLess(cold(k), 5*k+1)
        for c in (distributed(), distributed(fail=False), Roles(("1"*k,)*31)):
            bits = encode(c)
            self.assertEqual(decode(31, k, bits), (offers(c), c.answer()))
            self.assertEqual(len(bits), worst(31, k))

    def test_bad_inputs(self):
        self.assertEqual(unpack(2, 1, iter("0")), (False,))
        with self.assertRaises(RuntimeError):
            unpack(2, 1, iter("1"))
        with self.assertRaises(RuntimeError):
            unpack(3, 1, iter("111"))
        s = encode(Roles(("100", "010")))
        for cut in range(len(s)):
            with self.assertRaises(RuntimeError):
                decode(2, 3, s[:cut])
        with self.assertRaises(RuntimeError):
            decode(2, 3, s+"0")
