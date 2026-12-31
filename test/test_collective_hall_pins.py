import sys
import unittest
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import bank, hall, hall_pins as board


class Mirror(unittest.TestCase):
    def evaluate(self, p, kind, full=True):
        b = board.Array(p, kind, full=full)
        self.assertEqual(b.nets, 9*p.depth+3)
        _, events, stops, _ = b.predict(b.last+300)
        early, late = b.check_events(events)
        self.assertEqual(early+late, sum(g.cells for g in b.guards.values()))
        score, _, awards = b.read(stops)
        if p.ordered and kind != "beyond":
            self.assertEqual(score, hall.cuts(p.supply, p.rows, p.caps))
        self.assertEqual(awards, p.market().scan()[0] if full else ())
        return score

    def test_aperture(self):
        for p in board.cases():
            for kind in ("early", "late", "edge", 1385):
                self.evaluate(p, kind)
        self.assertEqual(self.evaluate(board.stress(), "edge"), (1, 1, 1))
        self.assertEqual(self.evaluate(board.stress(), "beyond"), (1, 0, 1))

    def test_mixed(self):
        rng = Random(6211)
        for _ in range(80):
            n, d = rng.randint(1, 10), rng.randint(1, 4)
            jobs = tuple(sorted(((*sorted(rng.choices(range(n+1), k=2)), rng.randint(1, n))
                                 for _ in range(d)), key=lambda job: job[1]))
            shut = tuple(tuple(sorted(rng.sample(range(n+1), k=2))) for _ in range(rng.randrange(5)))
            self.evaluate(hall.Day(n, jobs, shut), rng.randrange(4096), rng.choice((False, True)))

    def test_time_only(self):
        d = 12
        a, b = (board.Array(board.chain(d, x), 9263) for x in range(2))
        self.assertEqual(a.wires, b.wires)
        va, ha = a.program()
        vb, hb = b.program()
        self.assertEqual([v.words for v in va], [v.words for v in vb])
        changed = []
        for key, u, v in zip(a.ids, ha, hb, strict=True):
            self.assertEqual(u.end, v.end)
            self.assertEqual(len(u.frames), 2)
            self.assertEqual([q.packet for _, q, _ in u.frames], [q.packet for _, q, _ in v.frames])
            self.assertEqual(u.frames[-1], v.frames[-1])
            if bank.encode(u, u.end) != bank.encode(v, v.end):
                changed.append((key, u.frames[0][0]-v.frames[0][0]))
        self.assertEqual(changed, [(("shut", 0), board.STEP)])
        self.assertEqual(self.evaluate(a.p, a.kind), (0, 0, 0))
        self.assertEqual(self.evaluate(b.p, b.kind), (0, 0, (1 << d)-1))

    def test_forced(self):
        for v, lower in enumerate((1024, 2047)):
            self.assertEqual(self.evaluate(board.chain(10, v, True), 9263), (1, lower, 2047))

    def test_limits(self):
        for bad in (0, 65535):
            with self.assertRaises(RuntimeError):
                board.Array(board.stress(), "late", reserve=bad)
        for bad in ((0, 4, 0), (1, 5, 1), (3, 1, 1)):
            with self.assertRaises(RuntimeError):
                hall.Day(4, (bad,))
        with self.assertRaises(RuntimeError):
            hall.Day(4, ((0, 1, 2),), ((1, 1),))
