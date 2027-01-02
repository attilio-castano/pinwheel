"""Cross-check state changes, both counters and fixed costs from raw ticks."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import charges as c
from collective.feedback import IDENTITY, OPERATIONS, PHASES, ROTATE, graph
from collective.ring import Ring


class ChargeCode(unittest.TestCase):
    def test_patterns(self):
        for row in product((0, 1), repeat=5):
            left = c.stack(row, c.ZERO, 1, 0)
            right = c.stack(c.ZERO, row, 0, 1)
            self.assertEqual((len(left), len(right)), (53, 60))
            self.assertEqual(c.measure(left), c.Effect(IDENTITY, row).add(30, 16))
            self.assertEqual(c.measure(right), c.Effect(IDENTITY, c.ZERO, row).add(35, 18))

    def test_codebook(self):
        # Tabulate one symbol, then follow every entry without rerunning the four clocks.
        states, moves = graph()
        g = Ring(1)
        prices = [[g.counted(str(b), x)[2] for x in states] for b in range(2)]
        book = c.book()
        self.assertEqual(set(book), set(OPERATIONS))
        for op in OPERATIONS:
            code = book[op]
            self.assertEqual(len(code), 24)
            for q, start in enumerate(PHASES):
                i = states.index(start)
                a = b = 0
                for bit in map(int, code):
                    x, y = prices[bit][i]
                    a += x
                    b += y
                    i = moves[bit][i]
                self.assertEqual(i, op[q])
                self.assertTrue(9 <= a <= 16 and 4 <= b <= 8)

    def test_compose(self):
        rng = Random(415)
        for a, b in [(0, 0), (1, 1), (2, 5)]:
            first = c.Effect(IDENTITY)
            words = []
            for f in (ROTATE, (4,)*5, (3, 2, 2, 0, 4), (2, 0, 4, 3, 1)):
                def row(m):
                    return tuple(rng.randrange(m+1) for _ in IDENTITY)
                op = c.Effect(f, row(a), row(b))
                word = c.weighted(op, a, b)
                self.assertEqual(len(word), 635+53*a+60*b)
                expected = op.add(366+30*a+35*b, 192+16*a+18*b)
                self.assertEqual(c.measure(word), expected)
                words.append(word)
                first = first.then(expected)
            self.assertEqual(c.measure("".join(words)), first)

    def test_economical(self):
        for op in (c.Effect(IDENTITY), c.Effect(ROTATE, (0, -1, 2, 0, 3), (1, 1, 0, -9, 4)),
                   c.Effect(IDENTITY, (2,)*5, (-1,)*5)):
            effect = c.measure(c.economical(op))
            self.assertEqual(effect, op.add(effect.c[0]-op.c[0], effect.e[0]-op.e[0]))

    def test_fill(self):
        # Exercise every residue and tight margins, then spend each slack independently.
        for _, _, n, a, b in c.BASES:
            for u, v, w in [(0, 0, 0), (1, 0, 0), (0, 1, 0), (0, 0, 1), (4, 3, 2)]:
                x, y, z = n+5*u+3*v+24*w, a+2*u+2*v+14*w, b+u+v+8*w
                # Some individual words also work just outside the sufficient margins.
                if min(i-j for i, j in zip(c.slacks(x, y, z), (12, 22, 2))) < 0:
                    continue
                word = c.fill(x, y, z)
                self.assertEqual(len(word), x)
                self.assertEqual(c.measure(word), c.Effect(IDENTITY).add(y, z))
        self.assertEqual(c.measure(c.fill(150, 84, 45)), c.Effect(IDENTITY).add(84, 45))

    def test_rejections(self):
        with self.assertRaises(RuntimeError):
            c.weighted(c.Effect((5,)*5), 1, 1)
        with self.assertRaises(RuntimeError):
            c.weighted(c.Effect(IDENTITY, (1,)*5), 0, 1)
        with self.assertRaises(RuntimeError):
            c.stack(c.ZERO, (0, 3, 4, -1, 2), 0, 4)
        with self.assertRaises(RuntimeError):
            c.measure("010x")
        with self.assertRaises(RuntimeError):
            c.fill(149, 70, 41)
