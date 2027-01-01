import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import Holds
from collective.flow_polarity import code, invert_on_silence, reference, table


class Polarity(unittest.TestCase):
    def test_votes_and_debits(self):
        n = 5
        for x, s in product(range(1 << n), repeat=2):
            q = bool(x & s)
            y = x if q else x ^ 31
            report = invert_on_silence(n, s).report(Holds(x ^ 31))
            self.assertEqual(report.finish, Holds(y ^ 31))
            self.assertEqual(report.votes, (2*q, 2*(not q), int(not q or x != 31)))
            self.assertEqual(report.offers[-1], 2*(not q))
            self.assertEqual(report.holds[-1], 2*q)
            for i in range(n):
                self.assertEqual(report.offers[i], ((x & s) >> i & 1) + (1 - (y >> i & 1)))
                self.assertEqual(report.holds[i], 1+int(bool(q) or not (x >> i & 1)))

    def test_all_three_bit_predicates(self):
        for f in product(range(2), repeat=8):
            w = table(3, f)
            self.assertLessEqual(len(w), 17)
            for x, y in enumerate(f):
                p = reference(3, x, w)
                self.assertEqual(len(p.slots), 3*len(w)+5)
                r = p.report()
                self.assertEqual((r.count, r.finish), (y, Holds(7 ^ x)))

    def test_mark_then_restore(self):
        rows = ((0, 0), (3, 1), (13, 1), (7, 0), (8, 0), (11, 1))
        commands = code(4, rows)
        for x in range(16):
            want = next(y for k, y in reversed(rows) if x & k == k)
            p = reference(4, x, commands)
            t = p.split("01")
            r = p.check(t, simulate(t), "01")
            self.assertEqual((r.finish, r.count), (Holds(x ^ 15), want))
            before = tuple(p.events())[-4][2].early
            self.assertEqual(before & 15, x ^ (15 if want else 0))
            self.assertEqual(before >> 4, 1-want)

    def test_refusals(self):
        for f in (lambda: invert_on_silence(1, 2), lambda: code(2, [(1, 3)]),
                  lambda: reference(2, 4, []), lambda: reference(2, 2, [False]),
                  lambda: table(1, [1])):
            with self.assertRaises(RuntimeError):
                f()


if __name__ == "__main__":
    unittest.main()
