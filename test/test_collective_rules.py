"""The one-wire rules at three cuts. The pin runner adds upload and all public clocks."""
from itertools import product
from pathlib import Path
import random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.products import Chain, covers
from collective.rules import Circuit, Offer, Rule, check, evaluate, hold, ticks


class Rules(unittest.TestCase):
    def test_nand(self):
        for p, live, inv in product([4, 5], [False, True], [False, True]):
            r = Rule((0, 2), (5, 6), inv, live)
            c = Circuit(7, (r,), p)
            self.assertEqual(c.counts, (8, 2 if live else 1))
            for a, b in product("01", repeat=2):
                offer = Offer(a+"0"+b+"0000", ("11",) if live else ())
                w = check(c, offer)
                late = int(a+b != "11")
                self.assertEqual(w.delays, [late])
                self.assertEqual(w.logical[5:], "11" if late == inv else "00")
                self.assertTrue(all(w.raw[c.slot(i)+1] == 2 for i in range(7)))

    def test_stream_words(self):
        c = Chain((2, 3), 5, True).circuit
        self.assertEqual(tuple(len(im.words) for im in c.images()), (3, 7, 6, 6))
        self.assertEqual(c.counts, (8, 3, 3, 3))
        # No program contains query bits, demand bits, supplier bits or a branch.
        self.assertEqual(c.images()[0].words, (0x401818, 0xc0c00401001, 2))
        self.assertEqual(c.images()[1].words[-2], 0xc0400001001)

    def test_dependent_gates(self):
        # First read the same two facts. OR them in slot 3 and NAND in slot 4.
        # A different rule reads both outputs to produce XOR in slot 6.
        rules = (Rule((3, 4), (6,)), Rule((0,), (3,)), Rule((1,), (3,)),
                 Rule((0, 1), (4,), invert=True))
        c = Circuit(7, rules)
        for a, b in product("01", repeat=2):
            offer = Offer(a+b+"00000")
            self.assertEqual(check(c, offer).logical[-1], str(int(a != b)))
        # The requester can combine an ordinary input with a computed value.
        self.assertEqual(check(c, Offer("0001000")).logical, "0001101")

    def test_cover(self):
        c = Chain((2, 2), 5, True)
        words = ("00", "01", "10", "11")
        for x, a, b, y in product(words, repeat=4):
            case = c.offer(x, [(a, b)], y)
            pred = c.answer(case)
            self.assertEqual(pred, evaluate(c.circuit, case))
            self.assertEqual(pred, ticks(c.circuit, case).logical)
            self.assertEqual(pred[-1], str(int(covers(x, (a, b), y))))

    def test_all_three_layer_paths(self):
        c = Chain((2, 2, 2, 1))
        self.assertEqual(c.blocks, [(0, 1), (4, 5), (8, 9), (12,)])
        words = ("00", "01", "10", "11")
        for x, a, b, d, e, y in product(words, repeat=6):
            case = c.offer(x, [(a, b), (d, e), tuple(y)])
            found = any(x[i] == (a, b)[i][j] == (d, e)[j][k] == y[k] == "1"
                        for i, j, k in product(range(2), repeat=3))
            trace = c.answer(case)
            self.assertEqual(trace, evaluate(c.circuit, case))
            self.assertEqual(trace[-1], str(int(found)))

    def test_nonuniform(self):
        rng = random.Random(338)
        for p in (4, 6, 8):
            for _ in range(15):
                rules, rows = [], []
                for layer in range(3):
                    for sign, live in product((False, True), repeat=2):
                        tests = tuple(sorted(rng.sample(range(12*layer, 12*layer+8), 4)))
                        writes = tuple(range(12*layer+12, 12*layer+20))
                        if live:
                            rows.append(f"{rng.getrandbits(8):08b}")
                        rules.append(Rule(tests, writes, sign, live))
                c = Circuit(44, tuple(rules), p)
                offer = Offer(f"{rng.getrandbits(44):044b}", tuple(rows))
                check(c, offer, shift=[rng.randint(-700, 5) for _ in rules])

    def test_boundaries(self):
        c = Chain((31, 30), 5, True)
        self.assertEqual(c.circuit.width, 63)
        self.assertEqual(c.circuit.counts, (64,)+(30,)*32)
        self.assertEqual(sum(len(x.words) for x in c.circuit.images()), 225)
        offer = c.offer("1"*31, [("10"*15,)*31], "0"*29+"1")
        self.assertEqual(check(c.circuit, offer).logical[-1], "0")
        self.assertEqual([len(hold(n)) for n in (0, 2, 4, 514, 515, 1029)], [0, 1, 1, 1, 2, 3])
        for rejected in [lambda: Chain((34, 30), 5), lambda: Chain((31, 31), 5, True),
                         lambda: Rule((1, 1), (2,)), lambda: Rule((2,), (2,)),
                         lambda: Rule((0,), (3, 5), live=True),
                         lambda: Circuit(3, (Rule((0,), (2,), live=True),)).images(),
                         lambda: Circuit(4, (Rule((0,), (4,)),)), lambda: hold(3),
                         lambda: Circuit(6, (Rule((0, 1), (5,), live=True),), 5).images(),
                         lambda: check(c.circuit, offer, shift=[6]*32)]:
            with self.assertRaises(RuntimeError):
                rejected()

    def test_controls(self):
        c = Chain((2, 3), 5, True)
        raw = Circuit(7, c.circuit.rules, 5, False)
        rows = [("101", "011")]
        x = c.offer("11", rows, "111")
        self.assertEqual(ticks(raw, x, shift=(1, 0, 0)).logical, "1101100")
        self.assertEqual(check(c.circuit, x, shift=(-458, 5, -716)).logical, "1111101")
        y = c.offer("00", rows, "100")
        self.assertEqual(ticks(raw, y, recovery=False).logical, "0001111")
        self.assertEqual(check(c.circuit, y).logical, "0001100")
