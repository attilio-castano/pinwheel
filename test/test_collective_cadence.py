import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import cadence_pins as pins
from collective.cadence import biased, read
from collective.repair import block, divisor
from collective.stages_pins import distribute


class Cadence(unittest.TestCase):
    def test_parameters(self):
        for k in range(2, 65):
            for n in range(64, 64+k):
                for b in (0, 1, 7):
                    if (n+b) % k == 0:
                        with self.assertRaises(RuntimeError):
                            biased(n, k, b)
                        continue
                    m = biased(n, k, b)
                    self.assertEqual(m.stride*m.credits - m.low+1, 4*n+4*b+2)
                    self.assertEqual(m.high+m.low+2, m.stride)
                    self.assertTrue(1 <= m.high <= 256 and 1 <= m.low <= 256)

    def test_short(self):
        clocks = 0
        for a, b in product(product("01", repeat=4), repeat=2):
            rows = ("".join(a)+"000", "".join(b)+"000")
            for lags in product((0, 1), repeat=2):
                for n, cap in ((11, 0), (10, 1)):
                    o = read(rows, lags, n, ((2, cap), (3, cap)), (1, 0, 0))
                    clocks += len(o.meters)*o.deadline
                    self.assertEqual(o.expected, o.bit)
                    self.assertEqual(o.stops[0], 4*(n+o.capacity)+min(lags))
                    # Both possible clock dates, each with all choices of data lag.
                    for edge in (o.stops[0]+1, o.stops[0]+2):
                        for x, y in product((0, 1), repeat=2):
                            self.assertEqual(edge-x <= o.stops[1] and edge-y <= o.stops[2], o.bit)
        self.assertLess(clocks, 1_000_000)

    def test_boundary(self):
        for closed in (2, 3):
            rows = (block(12, 12-closed),)
            for offsets in product((0, 1), repeat=2):
                model = read(rows, (1,), 17, ((3, 0),), offsets)
                self.assertEqual(model.bit, closed == 3)
                self.assertEqual(model.stops[1]-model.stops[0], 2 if closed == 3 else -2)
            late = (2, 0) if closed == 3 else (0, 3)
            self.assertEqual(read(rows, (1,), 17, ((3, 0),), late, wrong=True).bit, closed != 3)
        with self.assertRaises(RuntimeError):
            read(("10",), (0,), 17, ((3, 0),), (0, 0))
        with self.assertRaises(RuntimeError):
            read(("1000",), (0,), 17, ((3, 0),), (0, 2))

    def test_contrasts(self):
        for period, price in ((56, 57), (60, 121)):
            n, ks, words = pins.contrasts(period)
            tests = tuple((k, 1) for k in (*ks, period))
            for word, final in zip(words, (1, price), strict=True):
                rows = distribute(word, (0, 1, 2), 3)
                for lags in product((0, 1), repeat=3):
                    v = read(rows, lags, n, tests, (1,)+(0,)*len(tests))
                    self.assertEqual(v.losses, (1,)*len(ks)+(final,))
                    self.assertEqual(v.bit, final == 1)
                    for m, events, stop in zip(v.meters, v.raw.hits, v.stops, strict=True):
                        wave = m.enables(v.deadline, events)
                        self.assertEqual(len(wave), v.deadline)
                        self.assertEqual(wave.index(2), stop+1)

    def test_lcm(self):
        for i in (0, 1):
            word = block(3969, 65+i)+block(3969, 65-i)
            self.assertEqual(divisor(word) % 3904 == 0, i == 0)
            rows = distribute(word, range(8), 8)
            for delays in product((0, 1), repeat=3):
                o = read(rows, (1, 0)*4, 7943, ((61, 0), (64, 0)), delays)
                self.assertEqual(o.bit, i == 0)
                self.assertEqual(o.capacity, 130)
