"""The graph solution, passive nets, timing and a sharp counterexample."""
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import bank, remoteness as rem, veto, veto_pins as vp
from collective.programs import binary


class Veto(unittest.TestCase):
    def test_small(self):
        self.assertEqual(rem.survey(3), dict(width=3, cases=4096,
                                            by_label=[6144, 3822, 1728, 570, 24]))

    def test_offers(self):
        g = vp.CYCLE
        self.assertEqual(rem.solve(g, (True,)*4)[0], (0, 1, 1, 2))
        self.assertEqual(rem.solve(g, (False, True, True, True))[0], (rem.OFF, 0, rem.DRAW, rem.DRAW))
        with self.assertRaisesRegex(RuntimeError, "shortest"):
            rem.check_moves(g, (True,)*4, (0, 1, 3, 2))
        self.assertEqual(rem.solve(vp.BRANCH, (True,)*9)[0], (0, 1, 2, 3, 4, -1, -1, -1, 3))

    def test_sharp(self):
        for m in range(1, 60):
            path = ((),)+tuple((i,) for i in range(m-1))
            loops = tuple((i,) for i in range(m))
            codes = []
            for g in path, loops:
                states = rem.history(g, ((True,)*m,)*(m+1))
                codes.append(tuple(s[-1] for s in states))
            self.assertEqual(codes[0][:-1], codes[1][:-1])
            self.assertNotEqual(codes[0][-1], codes[1][-1])
            self.assertEqual(rem.read(sum(codes[0]), m+1), m-1)
            self.assertEqual(rem.read(sum(codes[1]), m+1), rem.DRAW)
            self.assertEqual({rem.read(h, m+1) for h in range(m+2)}, set(range(-2, m)))

    def test_pulses(self):
        rng = Random(138645)
        for m in (2, 3, 7, 17):
            for lag in range(5):
                for wire_lag in range(7):
                    g = tuple(tuple(j for j in range(m) if not rng.randrange(4)) for _ in range(m))
                    n = rng.randrange(1, 55)
                    initial = tuple(bool(rng.randrange(2)) for _ in g)
                    offers = tuple((rng.randrange(m), binary(rng.randrange(2) for _ in range(n)))
                                   for _ in range(m+1))
                    a = veto.combine(m, n, offers)
                    states = rem.history(g, a, initial)
                    _, events, hits = veto.predict(g, offers, a, initial, lag, wire_lag, veto.fall(n, 0)+10)
                    self.assertEqual(tuple(sum(s) for s in zip(*states)), hits)
                    for i, seq in enumerate(events):
                        self.assertEqual(seq[:hits[i]], [344+8*j for j, v in enumerate(states) if v[i]])
                        self.assertEqual(veto.fall(n, hits[i]), seq[-1]+4)

    def test_wiring(self):
        vp.links(vp.BRANCH, (), 1, 4, 8)
        with self.assertRaisesRegex(RuntimeError, "three"):
            vp.links(((0,),)*4, (), 0, 0, None)
        a, b, c = (bank.Tap(0, k) for k in range(3))
        with self.assertRaisesRegex(RuntimeError, "Overlapping"):
            vp.disconnected([((a, b), (b, c))])
        self.assertEqual(vp.disconnected([((a, b), (b, bank.Tap(0, 0, 1)))]), 1)
        with self.assertRaisesRegex(RuntimeError, "completion"):
            veto.count(3, veto.fall(3, 2)+1)

    def test_seeds(self):
        ring = tuple(((i+1) % 9,) for i in range(9))
        first = rem.history(ring, ((True,)*9,)*18, (True,)+(False,)*8)
        second = rem.history(ring, ((True,)*9,)*18, (False, True)+(False,)*7)
        self.assertNotEqual(first, second)
        self.assertEqual(tuple(map(sum, zip(*first))), (9,)*9)
        self.assertEqual(tuple(map(sum, zip(*second))), (9,)*9)


if __name__ == "__main__":
    unittest.main()
