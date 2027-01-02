"""Independent transition checks and seam cases for the placement compiler."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import holds, placement_search, placements as pl
from collective.front_search import profiles


class PlacementTest(unittest.TestCase):
    def test_direct(self):
        self.assertEqual(placement_search.survey(holds.Wheel(3, (0, 2)), 2, 4),
                         (210, 72, 6, 18, 30))

    def test_sparse_all_bounds(self):
        for h in range(2, 34):
            for b in range(h):
                block = pl.sparse(h, b)
                self.assertEqual(block.size, 2*b-int(2*b >= h))
                self.assertEqual(len(block.layout[1]), h*b-b*(b+1)//2)
                self.assertEqual(pl.sparse(h, b, origin=0).size, 2*b)
                self.assertEqual(pl.first(block.wheel, block.src, block.cap), block.size)

    def test_pair(self):
        wheel = holds.Wheel(9, (0, 2, 4, 6, 8))
        p, q = tuple(range(8, 14)), (11, 13, 14, 15, 17, 18)
        a = pl.Block(wheel, p, q, pl.limit(6, 5), 10)
        b = a.then(p, a.cap)
        self.assertEqual(b.dst, pl.shift(p, 9))
        self.assertEqual(a.size+b.size, 21)
        self.assertEqual(b.then(q, a.cap).size, 10)
        catalog = tuple(profiles(6, 5))
        for block in (a, b):
            self.assertEqual(placement_search.joint(block, catalog, pairs=True), (132, 132**2))
            self.assertEqual(len(block.layout[1]), 15)
            shifted = pl.Block(wheel, pl.shift(block.src, -27), pl.shift(block.dst, -27),
                               block.cap, block.size)
            self.assertEqual(shifted.layout, block.layout)
        for f, g in product(catalog[::5], repeat=2):
            values = holds.replay(wheel.k, a.emit(f)+b.emit(g))
            self.assertEqual(tuple(holds.value(values, x) for x in p),
                             tuple(b.dst[g[y]] for y in f))

    def test_fixed_thresholds(self):
        block = pl.sparse(6, 4, origin=-5)
        floor = (0, 2, 2, 5, 5, 5)
        self.assertEqual(len(block.parts(floor)[1]), sum(block.cap)-sum(floor))
        for f in profiles(6, 4):
            if pl.allowed(floor, f):
                self.assertEqual(block.emit(f, floor=floor), block.emit(f))
            else:
                with self.assertRaisesRegex(RuntimeError, "arrival"):
                    block.emit(f, floor=floor)

    def test_late_turns(self):
        rng = Random(2687)
        for _ in range(180):
            k = rng.randrange(3, 32)
            h = rng.randrange(2, k)
            wheel = holds.Wheel(k, tuple(sorted(rng.sample(range(k), rng.randrange(1, k+1)))))
            p, q = [pl.shift(tuple(sorted(rng.sample(range(k), h))), rng.randrange(-200, 200))
                    for _ in range(2)]
            cap = tuple(sorted(rng.randrange(i, h) for i in range(h)))
            n, laps = pl.nearest(wheel, p, q, cap)
            dst = pl.shift(q, laps*k)
            self.assertLessEqual(pl.first(wheel, p, cap), n)
            lo, hi = pl.lengths(wheel, p, pl.shift(dst, -k), cap)
            self.assertIsNotNone(hi)
            self.assertGreater(lo, hi)
            block = pl.Block(wheel, p, dst, cap, n)
            placement_search.joint(block, [tuple(range(h)), cap], pairs=True)

    def test_full_and_forced(self):
        wheel = holds.Wheel(5, (0, 2, 4))
        src = tuple(range(5))
        cap = pl.limit(5, 2)
        with self.assertRaisesRegex(RuntimeError, "Full wheel"):
            pl.first(wheel, src, cap)
        with self.assertRaisesRegex(RuntimeError, "Full wheel"):
            pl.nearest(wheel, src, src, cap)
        self.assertEqual(pl.lengths(wheel, src, src, cap), (2, 0))
        self.assertEqual(pl.nearest(wheel, src, pl.shift(src, 6), src), (1, -1))
        all_wait = holds.Wheel(5, src)
        self.assertEqual(pl.first(all_wait, src, cap), 2)
        self.assertEqual(pl.lengths(all_wait, src, src, cap), (2, None))

    def test_reject(self):
        wheel = holds.Wheel(5, (0, 2, 4))
        src = (0, 2, 4)
        for bad in ((0, 1, 4), (0, 0, 2), (0, True, 2), (1, 2, 1)):
            with self.assertRaisesRegex(RuntimeError, "cap"):
                pl.first(wheel, src, bad)
        for bad in ((0, 1, 5), (0, 0, 2), (0, True, 2), (-3, 2, 3)):
            with self.assertRaisesRegex(RuntimeError, "placement"):
                pl.first(wheel, bad, (0, 1, 2))
        with self.assertRaisesRegex(RuntimeError, "length"):
            pl.Block(wheel, src, src, (2, 2, 2), 3)
