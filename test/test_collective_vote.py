"""Vote timing, one-clock uncertainty, leakage and control cases."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.compatibility import Roles
from collective.final_pins import distributed
from collective.final_veto import offers
from collective.vote import BOOT, Vote, end
from collective.vote_pins import ALIGNED, LAG, LEAD, wiring
from collective.window import Window
from collective.window_pins import staggered


class DuplexVote(unittest.TestCase):
    def test_words(self):
        o, n, a = Vote().programs(1)
        self.assertEqual(o.words, (0xc0401000801, 0x1003b000, 2))
        self.assertEqual(n.words, (0x80440400009, 0x100003c0, 2))
        self.assertEqual(a.words, (0x3c000000000004, 0x4008080c200003b1, 2))
        for j, (d, y) in enumerate(wiring(staggered())):
            if j%3 == 2:
                self.assertEqual(len(set(d)), 62)
                self.assertEqual({t.chip//3 for t in y}, {j//3})
            else:
                self.assertFalse(d or y)

    def test_all_inputs(self):
        words = ["".join(row) for row in product("012", repeat=2)]
        for p in (0, 1):
            for a, b in product(range(2-p), range(2+p)):
                w = Window(1, (0, p), ((1, a), (b, 1)))
                for pair in product(words, repeat=2):
                    Vote().predict(w, Roles(pair))

    def test_three_parties(self):
        words = ["".join(row) for row in product("012", repeat=2)]
        w = Window(1, (0,)*3, ((0,)*3,)*3)
        signals = {}
        for triple in product(words, repeat=3):
            c = Roles(triple)
            wave, _ = Vote().predict(w, c)
            key = offers(c), c.answer()
            self.assertEqual(signals.setdefault(key, wave.line), wave.line)
        self.assertEqual(len(signals), 7)
        self.assertEqual(len(set(map(bytes, signals.values()))), 7)

    def test_mask(self):
        # Different first misses can change when A starts driving,
        # even with identical union and verdict. O hides the difference.
        e = end(65)
        self.assertEqual(Vote().credit(65), e-117)
        a, b = [Vote().predict(ALIGNED, Roles((s, "1"*65)))[0]
                for s in ("0"+"1"*64, "1"*64+"0")]
        self.assertEqual(a.line, b.line)
        self.assertEqual(a.drives[2].index(2), e+3)
        self.assertEqual(b.drives[2].index(2), e+122-1)
        self.assertEqual(b.drives[5].index(2), e+122+2)
        self.assertEqual(a.stopped, b.stopped)

    def test_outside(self):
        for v, w, inputs, bits in (
            (Vote(launch=1), ALIGNED, ("1", "1"), "00"),
            (Vote(1, post_extra=1), LAG, ("1", "0"), "10"),
            (Vote(1, strobe_extra=1), LEAD, ("1", "1"), "01"),
            (Vote(), Window(1, (0, 0), ((0, 2), (0, 0))), ("0", "2"), "00"),
        ):
            self.assertEqual(v.ticks(w, Roles(inputs))[1], bits)
            with self.assertRaises(RuntimeError):
                v.predict(w, Roles(inputs))

    def test_crossover(self):
        v = Vote()
        for k in (1, 64, 65, 65535):
            for w in (LAG, LEAD):
                v.predict(w, Roles(("0"*k, "2"*(k-1)+"1")))
        for k in (31, 2098, 2099, 4096, 65535):
            self.assertEqual(BOOT+v.elapsed(k), 2099+4*k)
            self.assertEqual(BOOT+v.elapsed(k) < 5*k+1, k >= 2099)
        self.assertEqual(BOOT+v.elapsed(4096)+1, 18484)
        self.assertEqual(v.predict(staggered(), distributed(32))[1], "0"*31)
        self.assertEqual(v.predict(staggered(), distributed(32, False))[1], "1"*31)
