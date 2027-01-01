import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.admissions import Jobs, pairs, path
from collective.inhibition import Mask, Tape, live, resolve
from collective.inhibition_raw import simulate


class Admissions(unittest.TestCase):
    def test_every_graph_through_four(self):
        ticks = 0
        for n in range(1, 5):
            for rows in product(*(range(1 << j) for j in range(n))):
                for word in range(1 << n):
                    jobs = Jobs(rows, word)
                    t, r = jobs.verify()
                    chosen = int("".join(str(b) for b in reversed(t.replies)), 2)
                    self.assertEqual(r.expected, chosen.bit_count() % 2)
                    for i, conflicts in enumerate(rows):
                        self.assertEqual(bool(chosen >> i & 1),
                                         bool(word >> i & 1) and not chosen & conflicts)
                        self.assertEqual(t.private(i)[1:3*n:3],
                                         "".join("0" if conflicts >> j & 1 else "1"
                                                 for j in range(n)))
                    ticks += (2*n+1)*t.close
        self.assertLess(ticks, 2_000_000)

    def test_one_bit_queries(self):
        # Read back a whole six-vertex lower triangle from just two requests per trial.
        rows = (0, 1, 0, 6, 9, 21)
        for i, row in enumerate(rows):
            for j in range(i):
                _, r = Jobs(rows, (1 << i)+(1 << j)).verify()
                self.assertEqual(r.exported, row >> j & 1)

    def test_timing(self):
        ticks = 0
        for cut in (False, True):
            g = path(256, cut)
            a, first = g.schedule()
            t, r = g.verify()
            self.assertEqual(a.bit_count(), 128+cut)
            self.assertEqual(r.exported, int(cut))
            self.assertEqual((t.offers, t.clear, t.close), (1031, 4122, 7202))
            self.assertEqual(t.request, "1"*(3*257))
            for i, (_, date) in enumerate(r.dates):
                self.assertEqual((date-t.clear-4)//12, first[i])
            ticks += (2*t.teams+1)*t.close
        self.assertEqual(pairs(256), 32640)
        self.assertEqual(path(256).schedule()[0] ^ path(256, True).schedule()[0],
                         (1 << 256)-2)
        self.assertLess(ticks, 8_000_000)

    def test_anchor(self):
        t, r = path(5).verify()
        t2, r2 = path(5).verify(neutral=True)
        self.assertEqual(t.replies, t2.replies)
        self.assertEqual(r.dates, r2.dates[:-1])
        # Every job is silenced. One slot of silence wakes them all.
        broken = Tape(2, (Mask(1, 3), Mask(3, 0), Mask(3, 0)), (0, 1, 2))
        slots, = resolve(broken)
        self.assertEqual([live(s.phase) for s in slots], [0, 3, 3, 3])
        raw, = simulate(broken)
        self.assertEqual(raw.exported, 0)
        kept = Tape(3, broken.commands, broken.reads)
        self.assertEqual(kept.replies, (1, 0, 0))
        self.assertEqual(simulate(kept)[0].exported, 1)

    def test_domains(self):
        for rows, word in (((), 0), ((1,), 0), ((0, 2), 1), ((0, 1), 4), ((0,), -1)):
            with self.assertRaises(RuntimeError):
                Jobs(rows, word)
        for ops, reads in (((Mask(3, 0),), (0,)), ((Mask(1, -1),), (0,)),
                           ((Mask(0, 0),), (0, 0)), ((Mask(0, 0),)*16383, (0,))):
            with self.assertRaises(RuntimeError):
                Tape(1, ops, reads)
        self.assertEqual(Tape(1, (Mask(0, 0),)*16382, (0,)).offers, 65535)
