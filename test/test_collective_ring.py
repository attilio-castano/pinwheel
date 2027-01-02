"""Test the phase-program compiler against the raw clock recurrence."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.feedback import FIRST
from collective.ring import COMMANDS, LEFT, RIGHT, SWAP, Ring


def both(a, b):
    return "".join(min(x, y) for x, y in zip(a, b, strict=True))


class FeedbackRing(unittest.TestCase):
    def test_commands(self):
        for m in range(1, 33):
            g = Ring(m)
            base = g.counted("1"*(g.n-1), FIRST)
            self.assertEqual(base[0], g.point(m))
            self.assertEqual(base[2], (g.k, 2))
            for op in COMMANDS:
                a, b = g.ports((op,))
                self.assertEqual(both(a, b), g.send((op,)))
                self.assertEqual(len(a), g.length(1))
                for x in g.states:
                    dest = g.move(x, op)
                    q, out = g.raw(g.code(op)+"1"*g.n, g.point(x))
                    self.assertEqual(q, g.point(dest), (m, x, op))
                    self.assertEqual(g.read(out[-g.n:]), dest)
            self.assertEqual(g.bounds(), ((6*g.k-1, 6*g.k+1), (5, 7)))

    def test_all_four(self):
        g = Ring(1)
        for f in product(g.states, repeat=4):
            ops = g.compile(f)
            self.assertEqual(g.apply(ops), f)
            word = g.send(ops, monitor=False)
            self.assertEqual(g.length(len(ops), monitor=False), len(word))
            for i, dst in enumerate(f):
                q, output = g.raw(word[g.n:], g.point(i))
                self.assertEqual(q, g.point(dst))
                self.assertEqual(g.read(output[-g.n:]), dst)

    def test_compiler(self):
        rng = Random(843)
        for m in (2, 4, 5, 6, 7, 12, 29, 32):
            g = Ring(m)
            n = len(g.states)
            for f in [(0,)*n, tuple(reversed(g.states)), tuple(g.states),
                      *(tuple(rng.choices(g.states, k=n)) for _ in range(5)),
                      *(tuple(rng.sample(g.states, n)) for _ in range(5))]:
                ops = g.compile(f)
                self.assertLessEqual(len(ops), g.limit)
                self.assertEqual(g.apply(ops), f)
                if m <= 7 and ops:
                    a, b = g.ports(ops, monitor=False)
                    code = both(a, b)
                    self.assertEqual(len(code), g.length(len(ops), monitor=False))
                    _, rx = g.raw(code[1:])
                    self.assertEqual(g.decode("1"+rx, monitor=False), (f[m],))

    def test_limit(self):
        self.assertEqual(Ring(6).length(Ring(6).limit), 50527)
        self.assertEqual(Ring(7).length(Ring(7).limit, monitor=False), 62450)
        for x in (0, 33, 1.5):
            with self.assertRaises(RuntimeError):
                Ring(x)
        with self.assertRaises(RuntimeError):
            Ring(32).send((SWAP,)*164)
        with self.assertRaises(RuntimeError):
            Ring(2).compile((0, 2, 5, 6, 6, 0))

    def test_coverage(self):
        g = Ring(32)
        seen = set()
        count = 0
        for ops in g.batches():
            x = g.m
            a, b = g.ports(ops)
            self.assertLessEqual(len(a), 65535)
            self.assertEqual(a, g.send(tuple(op if op >= SWAP else op & LEFT for op in ops)))
            self.assertEqual(b, g.send(tuple(op if op >= SWAP else op & RIGHT for op in ops)))
            _, raw = g.raw(both(a, b)[1:])
            answers = g.decode("1"+raw)
            self.assertEqual(answers, tuple(g.trace(ops)))
            for op, y in zip(ops, answers, strict=True):
                seen.add((x, op))
                x = y
            count += 1
        self.assertEqual(count, 3)
        self.assertEqual(seen, set(product(g.states, COMMANDS)))
