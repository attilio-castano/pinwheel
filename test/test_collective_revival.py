import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.inhibition import live, resolve
from collective.inhibition_raw import simulate
from collective.revival import Sequence, cost, table
from collective.revival_search import minimum, verify


class Revival(unittest.TestCase):
    def test_all(self):
        ticks = 0
        for q in range(1, 5):
            for f, x, active in product(product(range(q), repeat=q), range(q), (True, False)):
                target = f[x] if active else x
                seq = Sequence(q, x, ((f, active),), 1 << target)
                t, r = seq.verify()
                self.assertEqual(t.active, cost(f)+2)
                self.assertEqual(r.exported, 1)
                ticks += (2*q+1)*t.close
        self.assertLess(ticks, 8_000_000)

    def test_composition(self):
        f = (1, 2, 0, 4, 3, 5, 6)
        g = (0, 2, 3, 4, 4, 3, 3)
        self.assertEqual((cost(f), cost(g)), (7, 5))
        for a, b, c in product((True, False), repeat=3):
            for x in range(7):
                seq = Sequence(7, x, ((f, a), (g, b), (f, c)), 21)
                t, r = seq.verify()
                self.assertEqual(r.exported, seq.path()[-1] in (0, 2, 4))
                self.assertEqual(t.active, 21)

    def test_cycle_and_control(self):
        cycle = (1, 2, 0)
        expected = ((0, 7, 2, 2, 2), (2, 0, 7, 4, 4), (4, 4, 0, 7, 1))
        for x in range(3):
            seq = Sequence(3, x, ((cycle, True),), 1 << cycle[x])
            t, r = seq.verify()
            row, = resolve(t)
            self.assertEqual(tuple(live(s.phase) for s in row[1:6]), expected[x])
            self.assertEqual(r.exported, 1)
            # An extra permanently live party prevents revival.
            broken = replace(t, teams=4)
            self.assertEqual(simulate(broken)[0].exported, 0)

    def test_independent_lengths(self):
        for size in (1, 2, 3):
            self.assertEqual(minimum(size)["lengths"], verify(size)["lengths"])
        self.assertEqual(cost((1, 1, 1, 1)), 3)
        self.assertEqual(len(table((0, 1, 2))), 0)

    def test_invalid(self):
        for f in ((), (1,), (0, -1), (True, 0), (1, 2)):
            with self.assertRaises(RuntimeError):
                table(f)
        with self.assertRaises(RuntimeError):
            Sequence(2, 2, (), 0)
