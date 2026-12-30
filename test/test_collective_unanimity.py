"""A shared word selects two independently specified five-state transducers."""
from itertools import permutations, product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import unanimity as u
from collective.charges import Effect, IDENTITY as ID, ZERO, measure


class Choice(unittest.TestCase):
    def test_six_pairs(self):
        for token, c, e in ((u.PLUS, 1, 0), (u.MINUS, -1, 0), (u.LOSE, 0, -1)):
            pair = u.literal(token)
            pair.check()
            self.assertEqual((pair.left.f, pair.right.f), (ID, ID))
            self.assertEqual(tuple(map(sum, pair.residual(Effect(ID), Effect(ID)))), (-c, -e))
        u.turn().check()
        for p in u.REPRESENTATIVES:
            u.literal(p).check()

    def test_permutations(self):
        for f in permutations(ID):
            for g in permutations(ID):
                pair = u.reversible(f, g)
                self.assertLessEqual(len(pair.low), 120)
                self.assertEqual((pair.left.f, pair.right.f), (f, g))
                self.assertEqual(sum(pair.left.c), sum(pair.right.c))
                self.assertEqual(sum(pair.left.e), sum(pair.right.e))
        for pair in u.relatives().values():
            pair.check()

    def test_redistribution(self):
        rotation = u.turn().right.f
        for top in product(range(-2, 3), repeat=4):
            row = top+(-sum(top),)
            prices = u.integrate(row)
            self.assertEqual(tuple(prices[j]-prices[i] for i, j in enumerate(rotation)), row)

    def test_all_ranks(self):
        rng = Random(32655)

        def row():
            return tuple(rng.randint(-1, 2) for _ in ID)

        for k in range(1, 6):
            for j in range(1, 6):
                lo = Effect(tuple(i % k for i in ID), row(), row())
                hi = Effect(tuple((i+1) % j for i in ID), row(), row())
                if j == k == 5 and sum(hi.e) > sum(lo.e):
                    lo, hi = hi, lo
                pair = u.compile_pair(lo, hi)
                pair.check()
                self.assertEqual(pair.baseline(lo, hi)[0], len(pair.low))

    def test_costs_and_wire(self):
        a = Effect(ID)
        extra = Effect(ID, ZERO, (1, 0, 0, 0, 0))
        merged = Effect((1, 1, 2, 3, 4))
        specs = [(a, a), (merged, extra), (a, merged.add(0, 1)),
                 (Effect((1, 0, 2, 3, 4)), a), (a, Effect(ID, (1,)*5, (-1,)*5))]
        common, programs = u.align(specs)
        for (lo, hi), pair in zip(specs, programs, strict=True):
            pair.check()
            self.assertEqual(pair.baseline(lo, hi), common)
            for flags in product(range(2), repeat=3):
                tx = [pair.high if flag else pair.low for flag in flags]
                wire = "".join(map(min, zip(*tx, strict=True)))
                self.assertEqual(wire, pair.high if all(flags) else pair.low)
        stream = programs[0]
        for step in programs[1:]:
            stream = stream.then(step)
        stream.check()

    def test_tight(self):
        with self.assertRaisesRegex(RuntimeError, "cannot increase"):
            u.compile_pair(Effect(ID), Effect((3, 4, 0, 2, 1), e=(1, 0, 0, 0, 0)))
        # Four alternatives survive on each branch. Total E rises by one on those inputs.
        a = measure("1110001010011011111")
        b = measure("1111011011011011111")
        self.assertEqual(set(a.f[:4]), set(b.f[:4]))
        self.assertEqual(len(set(a.f[:4])), 4)
        self.assertEqual((sum(a.e[:4]), sum(b.e[:4])), (20, 21))

    def test_invalid(self):
        with self.assertRaisesRegex(RuntimeError, "Unordered"):
            u.raw("1"*25, u.lower((1, 1, 2, 3, 4)).low)
        with self.assertRaises(RuntimeError):
            u.integrate((0, 1, 0, 0, 0))
        with self.assertRaises(RuntimeError):
            u.align(())
