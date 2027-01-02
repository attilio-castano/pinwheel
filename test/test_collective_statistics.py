import sys
import unittest
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import options, skew_pins as board, statistic_pins as experiment


class OrderStatistics(unittest.TestCase):
    def simulate(self, p, quotas, kind):
        rx = board.readers(p)
        wires, nets = board.layout(p, rx, board.lag(kind), quotas=quotas)
        self.assertEqual(nets, 3*p.k+2)
        first = len(rx)+3*p.k
        self.assertFalse(any(first <= tap.chip < first+len(quotas)
                             for pair in wires for line in pair for tap in line))
        last = board.times(p)[2]
        _, events, stops, replies = board.predicted(p, rx, wires, last+16, quotas=quotas)
        return rx, events, stops, replies

    def check(self, p, quotas, kind):
        rx, events, stops, replies = self.simulate(p, quotas, kind)
        jitter = experiment.validate(p, rx, quotas, events, stops, replies)
        self.assertEqual(sum(jitter), 3*p.k*(p.n+1)+sum(quotas))
        want = p.answers()
        for i, q in enumerate(quotas, len(rx)+3*p.k):
            j, short = experiment.decode(p.n, q, stops[i])
            if q <= len(want):
                self.assertEqual((j, short), (want[q-1], 0))
                votes = {experiment.choice(p.k, u, p.owners, j, replies) for u in range(p.owners)}
                self.assertEqual(len(votes), 1)
                self.assertTrue(p.check(j, votes.pop()))
            else:
                self.assertIsNone(j)
                self.assertEqual(q-short, len(want))

    def test_all_event_patterns(self):
        # All success/failure words, consecutive hits, first and last and every shortfall.
        for pattern in product((1, 2), repeat=5):
            p = options.Program((((1,),)*5, tuple((b,) for b in pattern)))
            for kind in ("edge", 8923, "late", "early"):
                self.check(p, (1, 2, 3, 4, 5, 6), kind)

    def test_masks(self):
        rng = Random(9941)
        for k, n, users in ((2, 9, 1), (3, 17, 2), (4, 11, 3), (7, 13, 4)):
            for _ in range(3):
                p = options.Program(tuple(tuple(tuple(rng.randrange(-1, 4) for _ in range(k))
                                                for _ in range(n)) for _ in range(users)))
                self.check(p, (1, n+1, 1, 4), rng.randrange(2000))

    def test_overrun_changes_the_plan(self):
        p = experiment.control()
        quotas = (1, 2, 3)
        self.check(p, quotas, "edge")
        rx, events, stops, replies = self.simulate(p, quotas, "beyond")
        with self.assertRaises(RuntimeError):
            experiment.validate(p, rx, quotas, events, stops, replies)
        self.assertEqual(experiment.decode(2, 1, stops[len(rx)+3]), (1, 0))
        self.assertEqual(experiment.choice(1, 0, 2, 1, replies), "1")

    def test_quota_fixtures(self):
        cases = [experiment.example(8, a, b) for a, b in ((False, False), (False, True), (True, True))]
        self.assertEqual([len(p.answers()) for p in cases], [56, 57, 58])
        for a, b in zip(cases, cases[1:]):
            self.assertEqual(sum(x != y for x, y in zip("".join(a.transmit()), "".join(b.transmit()),
                                                       strict=True)), 1)
        for p in cases:
            self.assertTrue(all(mask for rows in p.offers for row in rows for mask in row))
            self.check(p, (1, 28, 57, 513), 7001)
            rx = board.readers(p)
            self.assertEqual(len(board.program(p, rx, quotas=(57,))[0]), 61)

    def test_only_one_start_changes(self):
        p = experiment.example(12)
        rx = board.readers(p)
        signatures = []
        for q in (40, 513):
            self.check(p, (q,), 8981)
            ports, hosts = board.program(p, rx, quotas=(q,))
            self.assertEqual(len(ports), 90)
            self.assertEqual(max(h.end for h in hosts), 11884)
            signatures.append(([im.words for im in ports],
                               [(i, j, start, size, req.packet) for i, h in enumerate(hosts)
                                for j, (start, req, size) in enumerate(h.frames)]))
        (a, first), (b, second) = signatures
        self.assertEqual(a, b)
        self.assertEqual([x[:2] for x, y in zip(first, second, strict=True) if x != y],
                         [(len(rx)+3*p.k, 0)])

    def test_reject_outside_contract(self):
        p = experiment.control()
        for quotas in ((), (0,), (-1,), (1.2,), (True,), (4,)):
            with self.assertRaises(RuntimeError):
                board.detectors(p, quotas)
        for q, t in ((0, 368), (1, 370), (2, 368), (1, 392), (1, 395), (2, 413), (3, 380)):
            with self.assertRaises(RuntimeError):
                experiment.decode(p.n, q, t)


if __name__ == "__main__":
    unittest.main()
