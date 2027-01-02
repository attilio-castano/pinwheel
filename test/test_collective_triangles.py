"""Check the cyclic code, all 4096 small graphs and larger local encoders."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.counting import common
from collective.matrix_pins import ask, code, recover
from collective.product_bound import capacity, search
from collective.triangle_pins import graph, last_flip
from collective.triangles import count, costs, cyclic, literal, orbit


def read(g, encoder):
    return common(tuple(encoder(x, i) for i, x in enumerate(g)))


class Tripartite(unittest.TestCase):
    def test_readback(self):
        matrices = ["".join(y) for y in product("01", repeat=4)]
        for direct in (True, False):
            for b, c in product(matrices, repeat=2):
                u, v = code([b], 1, direct), code([c], 2, direct)
                record = "".join(str(int(x == y == "1")) for x, y in zip(u, v, strict=True))
                bc = recover(record if direct else record[:-1], direct)
                for a in matrices:
                    self.assertEqual(ask(a, bc), count((a, b, c)) % 2)
        self.assertEqual(len(code(matrices[:9], 1, False)), 64)
        self.assertEqual(len(code(matrices[:9], 2, True)), 72)
        with self.assertRaises(RuntimeError):
            code(matrices[:10], 1, False)

    def test_single_listener(self):
        self.assertEqual(search(reduce=True),
                         dict(reduced=True, first=701, pairs=3521, nine_left=3,
                              nine_both=0, best_minimum=8))
        # With no reserved products this is a weaker test. It must
        # leave room on the first side of this particular pair.
        f = (15, 23, 27, 45, 53, 57)
        self.assertGreaterEqual(capacity(f, set()), 9)
        self.assertLess(capacity(f, {x & y for x in f for y in f}), 9)

    def test_rotations(self):
        bases = orbit()
        self.assertEqual(len(bases), 36)
        sym = {g for g in bases if all((b, c, a) in g for a, b, c in g)}
        self.assertEqual(len(sym), 3)
        ours = []
        for j in range(3):
            words = [cyclic(x, j) for x in ("1000", "0100", "0010", "0001")]
            ours.append([sum(int(bit) << i for i, bit in enumerate(col))
                         for col in zip(*words, strict=True)])
        self.assertIn(tuple(sorted(zip(*ours, strict=True))), sym)
        self.assertEqual(ours[0], [1, 10, 12, 14, 2, 4, 15])

    def test_small(self):
        matrices = ["".join(y) for y in product("01", repeat=4)]
        totals = set()
        for g in product(matrices, repeat=3):
            c, y = count(g), read(g, cyclic)
            self.assertEqual(read(g, literal), c)
            self.assertEqual(y % 2, c % 2)
            self.assertLessEqual(y, 6)
            totals.add(c)
        self.assertEqual(totals, set(range(7)) | {8})
        self.assertEqual(read(("1110",)*3, cyclic), 6)
        self.assertEqual(read(("1111",)*3, cyclic), 2)

    def test_large(self):
        rng = Random(0x7A11)
        for depth in range(6):
            n, k = 2**depth, costs(depth)
            self.assertEqual(len(cyclic("1"*(n*n), 1)), k["parity"])
            self.assertEqual(len(literal("1"*(n*n), 1)), k["direct"])
            for g in [graph(n), last_flip(graph(n))]+[
                    tuple("".join(rng.choices("01", k=n*n)) for _ in range(3))
                    for _ in range(3)]:
                exact = count(g)
                self.assertEqual(read(g, literal), exact)
                self.assertEqual(read(g, cyclic) % 2, exact % 2)
        self.assertEqual(costs(5), dict(edges=1024, direct=32768, parity=16807, xors=21044))

    def test_domain(self):
        for x in ("", "0120", "010"):
            with self.assertRaises(RuntimeError):
                cyclic(x, 1)
        with self.assertRaises(RuntimeError):
            cyclic("1"*9, 0)
        with self.assertRaises(RuntimeError):
            literal("1", 3)
