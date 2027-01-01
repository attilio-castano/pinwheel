import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.rectangles import Box, Group, Program, inequality, inner, layout
from collective.standings import Balance


class Rectangles(unittest.TestCase):
    def test_alphabets(self):
        for p in (inner(3, 1, "single"), inner(3, 1, "dual"), inner(3, 3)):
            for x, y in product(range(8), repeat=2):
                expected = (x & y).bit_count() % 2
                self.assertEqual((p.row(x) >> y) & 1, expected)
                t = p.panel(x, y).tape()
                self.assertEqual(int(t.table[t.total(tuple(t.run()))]), expected)

    def test_membership(self):
        for p in (inequality(3), inequality(3, True)):
            for x, y in product((0, 3, 7), repeat=2):
                a = p.panel(x, y)
                t = a.tape()
                w = simulate(t)
                result = a.check(t, w)
                self.assertEqual(w.answer, int(x != y))
                self.assertEqual(result["winners"], (p.publish(x, True), p.publish(y, False)))
                for i, d in enumerate(w.dates[2:-1]):
                    paid = Balance.read(t, d).relay-1
                    self.assertEqual(paid, result["eligible"] >> i & 1)

    def test_mix(self):
        self.assertEqual(layout(7, 2, "mixed"), ((3,), (2, 2)))
        self.assertEqual(layout(7, 2, "dual"), ((1, 2), (2, 2)))
        for b, m, style, offers, width, slots in (
                (8, 1, "single", 255, 257, 518), (8, 1, "dual", 62, 34, 72),
                (8, 8, "mixed", 8, 10, 31), (7, 2, "mixed", 21, 17, 39)):
            p = inner(b, m, style)
            self.assertEqual((len(p.boxes), p.width, p.panel(0, 1).tape().active),
                             (offers, width, slots))
        self.assertEqual(inequality(8).width, 13)
        self.assertEqual(inequality(8, True).width, 258)

    def test_change(self):
        p = inner(4, 1, "dual")
        a = p.panel(1, 2, ((3, False),))
        b = p.panel(1, 2, ((3, True),))
        self.assertEqual(a.polls, b.polls)
        self.assertEqual(a.contest.listeners, b.contest.listeners)
        for board, y in ((a, 2), (b, 3)):
            t = board.tape()
            self.assertTrue(board.seal())
            w = simulate(t)
            self.assertEqual(w.answer, int(y == 3))
            self.assertEqual(board.check(t, w)["winners"][1], p.publish(y, False))
        self.assertEqual(sum(x != y for x, y in zip(a.tape().private(2), b.tape().private(2),
                                                  strict=True)), 1)

    def test_empty(self):
        p = Program(1, (2,), (Group(()), Group((Box(2, 2),), (), True)))
        t = p.panel(1, 1).tape()
        self.assertEqual(simulate(t).answer, 0)
        self.assertEqual(p.row(1), 0)

    def test_reject(self):
        for bad in (lambda: inner(4, 3, "dual"), lambda: inner(1, False),
                    lambda: inner(0, 1), lambda: inequality(9),
                    lambda: Program(2, (3,), (Group((Box(1, 1),)),)),
                    lambda: Program(2, (1,), (), (1, 2)),
                    lambda: Program(2, (), (Group((), (Box(0, 0),)),)),
                    lambda: inner(4, 2).publish(-1, True)):
            with self.assertRaises(RuntimeError):
                bad()
