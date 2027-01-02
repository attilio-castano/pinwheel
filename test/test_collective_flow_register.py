import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import Holds, schedule
from collective.flow_register import Layout, mask, one_hold, small


def encoded(n, x):
    return Holds(mask(n) ^ x)


class Register(unittest.TestCase):
    def test_every_map_on_two_bits(self):
        for f in product(range(4), repeat=4):
            a = schedule(8, one_hold(f))
            self.assertEqual(len(a.slots), 11)
            self.assertTrue(all(op.b is None for op in a.slots))
            for x, y in enumerate(f):
                self.assertEqual(a.report(encoded(2, x)).finish, encoded(2, y))
            for k in range(3):
                b = Layout(2, k)
                t = schedule(b.sites, b.table(f))
                self.assertEqual(len(t.slots), b.slots)
                for x, y in enumerate(f):
                    self.assertEqual(t.report(encoded(2, x)).finish, encoded(2, y))

    def test_split_does_not_change_the_function(self):
        for n in range(1, 6):
            f = tuple((5*x+3) % (1 << n) for x in range(1 << n))
            g = tuple((x >> 1) ^ x for x in range(1 << n))
            for k in range(n+1):
                b = Layout(n, k)
                p = schedule(b.sites, b.table(f, preserve=True))
                self.assertEqual(len(p.slots), b.slots-1)
                for x in range(1 << n):
                    y = g[f[x]]
                    self.assertEqual(p.report(encoded(n, x)).finish, encoded(n, x & f[x]))
                    t = b.program(x, (f, g), x % n)
                    r = t.report()
                    self.assertEqual(len(t.slots), 2+2*b.slots)
                    self.assertEqual(r.finish, encoded(n, y))
                    self.assertEqual(r.count, y >> (x % n) & 1)
                    if x in (0, mask(n)):
                        u = t.split("01")
                        self.assertEqual(t.check(u, simulate(u), "01"), r)

    def test_all_entries_are_independent(self):
        n = 3
        for k in range(n+1):
            b = Layout(n, k)
            zeros = (0,)*(1 << n)
            p = b.program(0, [zeros], 0).split("01")
            coords = set()
            for x, i in product(range(1 << n), range(n)):
                f = list(zeros)
                f[x] = 1 << i
                t = b.program(0, [f], 0).split("01")
                self.assertEqual((p.marker, p.select, p.table), (t.marker, t.select, t.table))
                edit = [(j, h) for j in range(p.teams) for h, (a, c) in
                        enumerate(zip(p.private(j), t.private(j), strict=True)) if a != c]
                cell, step = b.coordinate(x, i)
                self.assertEqual(edit, [(cell, 6*(step+1)+3)])
                coords.add(edit[0])
                self.assertEqual(b.program(x, [f], i).report().count, 1)
            self.assertEqual(len(coords), n << n)

    def test_workspace_reuse(self):
        # A reached edit propagates through both later maps. An unreachable edit is inert.
        f, g, h = (1, 2, 3, 0), (2, 1, 0, 3), (2, 3, 1, 0)
        for build in [small, Layout(2, 1).program]:
            for x in range(4):
                for f1 in (f, (3, *f[1:])):
                    y = h[g[f1[x]]]
                    p = build(x, (f1, g, h), 0)
                    t = p.split("01")
                    r = p.check(t, simulate(t), "01")
                    self.assertEqual((r.finish, r.count), (encoded(2, y), y & 1))
        b = Layout(2, 2)
        x = b.program(3, (f, g), 1).report()
        y = b.program(3, (f, g), 1, fuse=False).report()
        self.assertEqual((x.finish, x.count, x.offers), (y.finish, y.count, y.offers))
        self.assertNotEqual(x.holds, y.holds)
        self.assertEqual(len(x.votes)+2, len(y.votes))

    def test_refusals(self):
        b = Layout(2, 1)
        for f in (lambda: Layout(0, 0), lambda: Layout(2, 3),
                  lambda: b.program(4, (), 1), lambda: b.program(2, (), 2),
                  lambda: b.program(0, [(0,)], 1), lambda: small(0, [(1, 2, 3, 4)], 0),
                  lambda: b.coordinate(4, 1), lambda: b.coordinate(0, -1)):
            with self.assertRaises(RuntimeError):
                f()


if __name__ == "__main__":
    unittest.main()
