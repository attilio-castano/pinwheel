"""Check the delayed veto without Lean or simulators."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.compatibility import BODY, Roles
from collective.final_pins import distributed, wiring
from collective.final_veto import (BOOT, DRAIN, cold, decision, images, offers, predict,
                                   start_close, ticks)


class FinalVeto(unittest.TestCase):
    def test_images(self):
        o, n, a, r = images(1)
        self.assertEqual(o.words, (4, 0xc0400400801, 0x20000020, 0x10000000, 2))
        self.assertEqual(n.words, (0x80400400801, 4, 0x4000000000004, 0x20000000, 2))
        self.assertEqual(a.words, (4, 4, 0x8000000000004, 0x403c100000000001, 2))
        self.assertEqual(r.words, (4, 4, 4, 0x4008000800000001, 2))
        self.assertEqual([im.idle_enabled for im in (o, n, a, r)], [0, 0, 1, 0])

    def test_only_shared_line(self):
        d = wiring(7)[2][0]
        self.assertEqual(len(set(d)), 14)
        for i, pair in enumerate(wiring(7)):
            for line in pair:
                if line != d:
                    self.assertTrue(all(t.chip//4 == i//4 for t in line))

    def test_transcript(self):
        words = ["".join(row) for row in product("012", repeat=2)]
        signals = {}
        for rows in product(words, repeat=3):
            c = Roles(rows)
            w = predict(c, first=False)
            key = offers(c), c.answer()
            self.assertEqual(signals.setdefault(key, w.line), w.line)
            self.assertEqual(w.line[decision(2)], int(key[1]))
        self.assertEqual(len(signals), 7)
        self.assertEqual(len({bytes(d) for d in signals.values()}), 7)

    def test_hold(self):
        c = Roles(("10", "11"))
        end = start_close(2)
        w = predict(c)
        self.assertEqual(w.hits, [end-4, end])
        self.assertEqual(w.stopped, [end+11, end+7, end, end+10,
                                     end+11, end+11, end+4, end+10])
        self.assertEqual(w.drives[2][end], 1)
        self.assertEqual(w.drives[6][end], 0)
        self.assertEqual(w.line[end+6], 0)
        broken = ticks(c, marker=False)
        self.assertEqual(broken.line[end+6], 1)
        self.assertEqual(broken.line[end+7], 0)

    def test_full_width(self):
        for n in (1, 4, 64, 65, 65535):
            w = predict(Roles(("0"*n, "2"*(n-1)+"1")))
            self.assertEqual(w.hits, [BODY+4*(n-1), BODY+4*n])
            self.assertEqual(BOOT+len(w.line)+DRAIN, cold(n))
        with self.assertRaises(RuntimeError):
            Roles(("2"*65536,)*2)

    def test_cold_crossover(self):
        yes, no = distributed(fail=False), distributed()
        self.assertEqual(set(yes.columns()), set(distributed(32, False).columns()))
        self.assertEqual(len(set(yes.columns())), 32)
        self.assertTrue(yes.answer())
        self.assertFalse(no.answer())
        self.assertEqual(offers(no), offers(yes))
        a, b = predict(yes), predict(no)
        changes = [j for j, (x, y) in enumerate(zip(a.line, b.line, strict=True)) if x != y]
        self.assertEqual(changes, [decision(4096)])
        self.assertEqual(cold(4096), 18946)
        self.assertEqual((32**4096).bit_length(), 20481)
        self.assertEqual(cold(2561), 5*2561+1)
        self.assertLess(cold(2562), 5*2562+1)
