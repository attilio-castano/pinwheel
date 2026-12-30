"""Check the ownership certificate, tensor coefficients and emitted XOR programs."""
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.counting import common
from collective.ownership import certified, crossing, cycle_terms, plan


def cycle(k):
    return tuple((i, (i+1) % k) for i in range(k))


def direct(n, edges, tables):
    vertices = sorted({u for edge in edges for u in edge})
    total = 0
    for point in product(range(n), repeat=len(vertices)):
        x = dict(zip(vertices, point, strict=True))
        total += all(table[n*x[u]+x[v]] == "1"
                     for table, (u, v) in zip(tables, edges, strict=True))
    return total


def maximum_width(edges):
    """Brute force all edge colorings modulo global complement."""
    incidence = [[j for j, e in enumerate(edges) if v in e] for v in set(sum(edges, ()))]
    must_split = [sum(1 << j for j in js) for js in incidence if len(js) >= 2]
    return max(sum(0 < (bits & mask) < mask for mask in must_split)
               for bits in range(1 << (len(edges)-1)))


class Ownership(unittest.TestCase):
    def test_certificate(self):
        for size, maximum in ((5, 1), (4, 2)):
            pairs = list(combinations(range(size), 2))
            for counts in product(range(maximum+1), repeat=len(pairs)):
                edges = tuple(e for e, c in zip(pairs, counts, strict=True) for _ in range(c))
                if not edges:
                    continue
                p = plan(2, edges)
                width = maximum_width(edges)
                self.assertEqual(len(crossing(edges, p.cut)), width, edges)
                self.assertEqual(p.lower, 2**width, edges)
                self.assertEqual(p.colors is not None, p.lower == p.positions)
                self.assertEqual(p.colors is not None, all(not b.odd_cycle for b in p.blocks))
                self.assertEqual(certified(edges, p.colors), p.colors is not None)
                leaf = any(len(b.shared) < len(b.vertices) for b in p.blocks)
                self.assertEqual(p.positions < p.direct, leaf or p.colors is None)
        self.assertFalse(certified(cycle(4), (1, 1, 0, 0)))
        with self.assertRaises(RuntimeError):
            crossing(cycle(4), (1, 2, 1, 0))

    def test_odd_identity(self):
        # Evaluation on the independent one-hot bases certifies the
        # multilinear identity, including all 2^28 inputs of a 7-cycle.
        for length in (3, 5, 7):
            terms = cycle_terms(length)
            self.assertEqual(len(terms), 2**length-1)
            masks = [[sum(1 << j for j, t in enumerate(terms) if (t[i] >> k) & 1)
                      for k in range(4)] for i in range(length)]
            for pair in product(range(4), repeat=length):
                bits = (1 << len(terms))-1
                for row, k in zip(masks, pair, strict=True):
                    bits &= row[k]
                target = all(pair[i]//2 == pair[i-1] % 2 for i in range(length))
                self.assertEqual(bits.bit_count() % 2, target, pair)

    def test_circuits(self):
        for n, cost in ((2, 4), (4, 44), (8, 372), (16, 2860)):
            p = plan(n, cycle(3))
            for i in range(3):
                enc = p.encoder(i)
                circuit = enc.circuit()
                self.assertEqual(circuit.symbolic(), enc.masks)
                self.assertEqual(len(circuit.adds), cost)
        five = plan(4, cycle(5))
        local = [five.encoder(i) for i in range(5)]
        self.assertEqual(sum(sum(m.bit_count()-1 for m in set(e.masks)) for e in local), 871)
        self.assertEqual(sum(e.xors for e in local), 266)
        self.assertEqual(five.positions, 961)

    def test_joins(self):
        rng = Random(13377)
        for n, edges in [(n, cycle(3)) for n in range(2, 11)]+[
                (3, ((4, 6),)), (5, cycle(2)), (4, cycle(3)+((0, 1),)),
                (4, ((4, 3), (4, 0), (1, 0), (2, 1), (3, 2))),
                (2, cycle(7)), (2, cycle(6)), (3, cycle(3)+((10, 11), (11, 6))),
                (2, cycle(3)+((3, 4), (5, 4), (3, 5))),
                (3, cycle(3)+((0, 3), (4, 3), (4, 0))), (2, ((1, 2), (3, 2), (2, 4)))]:
            p = plan(n, edges)
            local = [p.encoder(i) for i in range(len(edges))]
            for e in local:
                self.assertEqual(e.circuit().symbolic(), e.masks)
            for density in (0, .25, .5, .8, 1):
                tables = tuple("".join(str(int(rng.random() < density)) for _ in range(n*n))
                               for _ in edges)
                rows = tuple(e.encode(x) for e, x in zip(local, tables, strict=True))
                self.assertEqual({len(x) for x in rows}, {p.positions})
                self.assertEqual(common(rows) % 2, direct(n, edges, tables) % 2, (p, tables))

    def test_limits(self):
        self.assertEqual(plan(2, cycle(3)+((1, 0),)).positions, 8)
        self.assertEqual(plan(4, cycle(3)+((0, 3),)).positions, 64)
        self.assertEqual(plan(6, cycle(3)).positions, 182)
        self.assertEqual(plan(4, cycle(7)).positions, 16129)
        huge = plan(4, cycle(9))
        self.assertFalse(huge.fits)
        with self.assertRaises(RuntimeError):
            huge.encoder(0)
        for n, edges in ((2, ()), (1, cycle(5)), (2, ((3, 3),)), (2, ((2, -1),))):
            with self.assertRaises(RuntimeError):
                plan(n, edges)
