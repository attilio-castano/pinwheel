"""Charge and terminal-time checks for the nine-symbol calendar."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import bursts as b, feedback as f
from collective.ring import Ring
from collective.ring_pins import START, pulses


class Calendar(unittest.TestCase):
    def test_minimum(self):
        for n in range(1, 9):
            self.assertEqual(list(b.independent(n)), [])
        answers = list(b.independent(9))
        self.assertEqual(len(answers), 75)
        self.assertIn((0, 14, *b.WORDS, 1), answers)
        self.assertEqual(f.graph()[0][14], b.ON)

    def test_private(self):
        for rows in product(("01", "00", "11", "10"), repeat=3):
            words = [b.encode(x) for x in rows]
            joint = "".join(map(min, zip(*rows, strict=True)))
            self.assertEqual(b.encode(joint), "".join(map(min, zip(*words, strict=True))))

    def test_raw(self):
        g = Ring(1)
        for k in range(1, 9):
            seen = set()
            for bits in product("01", repeat=k):
                joint = "".join(bits)
                wire = b.encode(joint)
                n, runs, last = answer = b.statistics(joint)
                seen.add(answer)
                end, _, costs = g.counted(wire[1:], f.FIRST)
                self.assertEqual(end, (b.OFF, b.ON)[last])
                self.assertEqual(costs, (2+6*k-n-runs+last, 2+3*k-runs))
                size = START//2+4*len(wire)+b.latest(k)+16
                _, _, _, before, done = pulses((wire, "1"*len(wire)), 11, b.credits(k), size)
                self.assertEqual(before, costs)
                self.assertEqual(b.decode(k, *(t-4*len(wire) for t in done)), answer)
            self.assertCountEqual(map(b.statistics, b.witnesses(k)), seen)

    def test_observation_noise(self):
        for k in (1, 2, 6, 13, 24):
            feasible = {}
            for x in b.witnesses(k):
                truth = b.statistics(x)
                c, e = b.delays(*truth)
                pairs = sum(a == d == "1" for a, d in zip(x, x[1:]))
                for o, u, v in product((-1, 0, 1), repeat=3):
                    self.assertEqual(b.adjacent(c+u, e+v), pairs)
                    self.assertEqual(b.observed(k, 100+o, 100+c+u, 100+e+v), truth)
                    self.assertEqual(feasible.setdefault((c+u-o, e+v-o), truth), truth)
            for dc, de in product(range(b.latest(k)+4), repeat=2):
                if (dc, de) not in feasible:
                    with self.assertRaises(RuntimeError):
                        b.observed(k, 0, dc, de)

    def test_two_ticks_can_confuse(self):
        self.assertEqual(b.delays(*b.statistics("10")), (17, 33))
        self.assertEqual(b.delays(*b.statistics("11")), (18, 29))
        self.assertEqual(b.observed(2, 0, 17, 31), b.statistics("10"))

    def test_exact_deadline(self):
        for k in list(range(1, 26)) + [b.MAX_SLOTS-1, b.MAX_SLOTS]:
            self.assertEqual(b.delays(*b.statistics(("10"*k)[:k]))[1], b.latest(k))
            if k <= 25:
                self.assertEqual(max(max(b.delays(*b.statistics(x))) for x in b.witnesses(k)),
                                 b.latest(k))

    def test_capacity(self):
        k = b.MAX_SLOTS
        self.assertEqual(k, 7281)
        self.assertLessEqual(len(b.encode("1"*k)), 65535)
        self.assertLessEqual(max(b.credits(k)), 65535)
        for x in ("0"*k, "1"*k, ("10"*k)[:k], ("01"*k)[:k]):
            stops = b.delays(*b.statistics(x))
            self.assertLessEqual(max(stops), b.latest(k))
            self.assertEqual(b.decode(k, *stops), b.statistics(x))
        with self.assertRaisesRegex(RuntimeError, "exceed"):
            b.encode("1"*(k+1))
        with self.assertRaisesRegex(RuntimeError, "Impossible"):
            b.decode(7, 49, 53)
        with self.assertRaisesRegex(RuntimeError, "Impossible"):
            b.decode(7, 48, 52)
