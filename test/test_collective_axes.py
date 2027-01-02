import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.axes import axes
from collective.duplex_raw import simulate
from collective.rectangles import inner


class Axes(unittest.TestCase):
    def test_corner(self):
        for corrected in (False, True):
            p = axes(2, corrected=corrected)
            a = p.panel(2, 3)
            t = a.tape()
            r = simulate(t)
            self.assertEqual(a.check(t, r)["offers"], (3 if corrected else 1,))
            self.assertEqual(r.answer, int(corrected))

    def test_lengths(self):
        p = axes(8)
        self.assertEqual((len(p.columns), p.width, len(p.boxes)), (31, 33, 60))
        t = p.panel(0, 255).tape()
        self.assertEqual((t.active, t.teams), (70, 63))
        self.assertEqual((3*t.teams+6, t.close), (195, 1996))
        for d in range(1, 5):
            q = axes(5, d)
            codes = [q.publish(x, False) for x in range(32)]
            self.assertEqual(codes, sorted(set(codes)))
            self.assertEqual(len(q.columns), 2**d+2**(5-d)-1)

    def test_individual(self):
        changed = 0
        for x, y in product((0, 4, 5, 11, 15), repeat=2):
            votes = []
            for p in (axes(4), inner(4, 1, "dual")):
                a = p.panel(x, y)
                t = a.tape()
                w = simulate(t)
                v = a.check(t, w)
                votes.append((v["offers"], v["eligible"].bit_count()))
                self.assertEqual(w.answer, (x & y).bit_count() % 2)
            self.assertEqual(votes[0][0], votes[1][0])
            changed += votes[0][1] != votes[1][1]
        self.assertGreater(changed, 0)

    def test_split(self):
        for f in (lambda: axes(1), lambda: axes(3, 3), lambda: axes(4, False)):
            with self.assertRaises(RuntimeError):
                f()
