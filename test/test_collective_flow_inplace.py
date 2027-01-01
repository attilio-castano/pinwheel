import sys
import unittest
from itertools import product
from random import Random
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import Holds
from collective.flow_inplace import Edit, edits, in_place
from collective.flow_logic import Bank, Update
from collective.flow_reduce import Conflict, fuse, reductions, simplify


def result(program, x):
    for u in program:
        x = u.apply(x)
    return x


def minimum(n, values):
    # Exhaust masks, using only complete function tables. Default to KEEP on a miss.
    size = 2
    for s in range(1 << n):
        seen = {}
        good = True
        for x, y in enumerate(values):
            for i in range(n):
                key = (bool(x & s), i, x >> i & 1)
                want = y >> i & 1
                if seen.setdefault(key, want) != want:
                    good = False
                    break
            if not good:
                break
        if good:
            size = min(size, int(any(not c and want != z for (c, _, z), want in seen.items())))
    return size


class InPlace(unittest.TestCase):
    def test_sparse_edits(self):
        for n in range(1, 5):
            for a, b, merge in product(range(1 << n), range(1 << n), (False, True)):
                q = Edit(a, b, merge)
                u = q.updates(n)
                self.assertEqual(len(u), 3*int(a != b))
                for x in range(1 << n):
                    self.assertEqual(result(u, x), q.apply(x))

    def test_every_two_bit_map(self):
        b = Bank(2)
        for values in product(range(4), repeat=4):
            moves = edits(2, values)
            u = in_place(2, values)
            t = simplify(u)
            self.assertLessEqual(len(moves), 4)
            self.assertLessEqual(len(t), len(u))
            for x, y in enumerate(values):
                self.assertEqual(result(u, x), y)
                self.assertEqual(result(t, x), y)
                p = b.program(x, u, 0)
                self.assertEqual(len(p.slots), 2 + 45*len(moves))
                self.assertEqual(p.report().finish, Holds(3 ^ y))

    def test_random_maps(self):
        rng = Random(724)
        for n in range(1, 7):
            count = 1 << n
            f = [rng.randrange(count) for _ in range(count)]
            u = in_place(n, f)
            v = simplify(u)
            self.assertEqual([result(u, x) for x in range(count)], f)
            self.assertEqual([result(v, x) for x in range(count)], f)
            b = Bank(n)
            for rules in (u, v):
                p = b.program(0, rules, 0)
                t = p.split("01")
                self.assertEqual(p.check(t, simulate(t), "01").finish, Holds((count-1) ^ f[0]))

    def test_exact_neighbor_reduction(self):
        rng = Random(73)
        for n in range(1, 7):
            count = 1 << n
            for _ in range(250 if n < 5 else 48):
                u, v = (Update(rng.randrange(count),
                               tuple(rng.randrange(16) for _ in range(n))) for _ in range(2))
                f = [v.apply(u.apply(x)) for x in range(count)]
                for cert in reductions(u, v):
                    if isinstance(cert, Conflict):
                        x, y, i = cert.x, cert.y, cert.i
                        self.assertFalse((x ^ y) >> i & 1)
                        self.assertEqual(bool(cert.sources & x), bool(cert.sources & y))
                        self.assertTrue((f[x] ^ f[y]) >> i & 1)
                    else:
                        self.assertEqual([cert.apply(x) for x in range(count)], f)
                r = fuse(u, v)
                self.assertEqual(2 if r is None else int(not r.short), minimum(n, f))

    def test_invalid_input(self):
        for f in (lambda: Edit(0, 4).updates(2), lambda: edits(2, (1, 2)),
                  lambda: Edit(True, 0), lambda: edits(1, (1, 3)), lambda: fuse(None, None)):
            with self.assertRaises(RuntimeError):
                f()


if __name__ == "__main__":
    unittest.main()
