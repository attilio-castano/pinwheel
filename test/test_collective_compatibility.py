"""Supply/need compatibility on a shared line. RTL and gates use the pin runner."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.compatibility import BODY, Profile, Timing, check, ticks
from collective.compatibility_pins import large


class Compatibility(unittest.TestCase):
    def test_images(self):
        a, b, c = Timing().images(1)
        self.assertEqual(a.words, (0xc0c00400801, 2))
        self.assertEqual(b.words, (0x80400400801, 2))
        self.assertEqual(c.words, (0x8000000000004, 0x403c100000000001, 0x104007e0, 2))
        x, y, z = Timing(window=True).images(1)
        self.assertEqual(x.words[0], 0xc0c00800801)
        self.assertEqual(y.words[0], 0x80420400009)
        self.assertEqual(c.words, z.words)

    def test_early_and_late(self):
        early = Profile(("011", "111"))
        late = Profile(("111", "110"))
        yes = Profile(("111", "112"))
        self.assertEqual(check(early).hits, [BODY, BODY+261])
        self.assertEqual(check(late).hits, [BODY+269, BODY+8])
        self.assertEqual(check(yes).hits, [BODY+20]*2)
        self.assertEqual(early.transcript(), "0111")
        self.assertEqual(late.transcript(), "0001")
        self.assertEqual(yes.transcript(), "0010")

    def test_two_parties(self):
        words = ["".join(x) for x in product("012", repeat=2)]
        for a, b in product(words, repeat=2):
            c = Profile((a, b))
            ok = all(int(x)+int(y) >= 2 for x, y in zip(a, b, strict=True))
            self.assertEqual(c.answer(), ok)
            self.assertEqual(c.transcript()[-1], str(int(not ok)))
            check(c)
            for p in (4, 6, 8):
                t = Timing(p, True)
                for d in range(t.center+1):
                    check(c, t, (0, d))

    def test_three_parties(self):
        for row in product("012", repeat=3):
            c = Profile(row)
            check(c)
            for p in (4, 6, 8):
                times = Timing(p, True)
                check(c, times, (times.center, 0, 1))

    def test_boundaries(self):
        for p in (4, 6, 8):
            t = Timing(p, True)
            c = Profile(("0", "2"))
            bad = ticks(c, t, (0, t.center+1))
            self.assertEqual([s[-1] for s in bad.reads], ["0", "0"])
            with self.assertRaises(RuntimeError):
                check(c, t, (0, t.center+1))
        self.assertEqual(ticks(Profile(("2", "0")), phases=(0, 1)).reads, ["001", "000"])
        self.assertEqual(ticks(Profile(("1", "0")), Timing(window=True, marker=False),
                               (0, 1)).reads, ["111", "110"])
        self.assertEqual(ticks(Profile(("00000", "11111")), Timing(duration=13)).reads,
                         ["0100011"]*2)
        for rows in ((), ("1",), ("0", "02"), ("0", "3"), ("2"*63,)*2):
            with self.assertRaises(RuntimeError):
                Profile(rows)

    def test_crossover(self):
        yes, no = large()
        self.assertEqual(len(set(yes.columns())), 32)
        a, b = check(yes), check(no)
        self.assertEqual([s[-1] for s in a.reads], ["1"]*31)
        self.assertEqual([s[-1] for s in b.reads], ["0"]*31)
        self.assertEqual(sum(x != y for x, y in zip("".join(yes.items), "".join(no.items),
                                                   strict=True)), 1)
        self.assertEqual(a.raw[0][:BODY+4*62], b.raw[0][:BODY+4*62])
        self.assertEqual(4*62+3, 251)
        self.assertEqual((32**62).bit_length(), 311)
        self.assertEqual((3**62).bit_length(), 99)
