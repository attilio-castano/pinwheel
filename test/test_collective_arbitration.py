import sys
import unittest
from itertools import product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.arbitration import Contest, lower_bits, play
from collective.arbitration_raw import measure


class Arbitration(unittest.TestCase):
    def test_small(self):
        # All triples through three bits, then all 3-party two-round matches at two bits.
        ticks = 0
        for width, count in ((1, 1), (2, 1), (3, 1), (2, 2)):
            for rows in product(product(range(1 << width), repeat=count), repeat=3):
                c = Contest(width, rows)
                r = measure(c)
                self.assertEqual(r.exported, sum(map(max, zip(*rows, strict=True))) % 2)
                self.assertEqual(r.sample, c.period+7+4*(count-sum(c.replies)))
                ticks += (2*c.teams+1)*c.close
        self.assertLess(ticks, 8_000_000)

    def test_flag(self):
        for votes in product("01", repeat=3):
            for x, y, z in product(range(4), repeat=3):
                c = Contest(2, ((x,), (y,), (z,)), votes)
                r = measure(c)
                yes = [v for v, a in zip(votes, (x, y, z), strict=True) if a == max(x, y, z)]
                self.assertEqual(r.exported, "1" in yes)
                self.assertEqual(c.opposed, (int("0" in yes),))

    def test_repeat(self):
        rows = ((128, 255, 127, 32, 255), (127, 255, 128, 63, 0), (0, 255, 1, 45, 255))
        c = Contest(8, rows)
        r = measure(c)
        self.assertEqual(c.leaders, ((0,), (0, 1, 2), (1,), (1,), (0, 2)))
        self.assertEqual(c.read_clocks(*r.dates[0]), (13, 2))
        phases = {p for slot in play(c) for p in slot.phase}
        self.assertEqual(phases, {0, 4, 5})
        self.assertEqual(c.private_scores(1), (16, 2))
        self.assertEqual(c.read_clocks(*r.dates[2]), c.private_scores(2))

    def test_shift(self):
        c = Contest(2, ((1, 2), (2, 1), (3, 0)))
        self.assertEqual(c.replies, (1, 0))
        ref = measure(c)
        v = measure(c, 1, wrong=True)
        self.assertEqual(ref.exported, 1)
        self.assertEqual(v.exported, 0)
        self.assertEqual(v.broadcast, ref.broadcast)
        self.assertEqual(v.dates, ref.dates)
        self.assertEqual(v.sample, ref.sample-3)

    def test_price(self):
        for q, m, n in product(range(2, 12), (1, 2, 6), (1, 2, 9, 24)):
            cost = lower_bits(q, m, n)
            for p in range(1, q):
                self.assertLessEqual(comb(n+p-1, p)**m, (p+1)**cost)
            if n > 1:
                self.assertTrue(any(comb(n+p-1, p)**m > (p+1)**(cost-1)
                                    for p in range(1, q)))
        self.assertGreaterEqual(lower_bits(512, 2, 2**48), 4429)

    def test_size(self):
        c = Contest(48, ((0, 0), (1, 1)))
        self.assertEqual((c.offers, c.slots, c.active), (394, 98, 96))
        self.assertEqual(736+340+c.close+245, 4055)
        self.assertEqual(Contest(32, ((0,)*500,)).offers, 65504)
        self.assertEqual(Contest(16382, ((0,),)).offers, 65535)
        for width, rows, flags in ((0, ((1,),), ()), (2, ((4,),), ()), (1, ((-1,),), ()),
                                   (1, ((1,), (0, 1)), ()), (1, ((0,),), ("11",)),
                                   (32, ((0,)*501,), ()), (16383, ((0,),), ())):
            with self.assertRaises(RuntimeError):
                Contest(width, rows, flags)
