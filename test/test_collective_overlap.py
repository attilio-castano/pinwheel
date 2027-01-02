import sys
import unittest
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import overlap_pins as pins
from collective.overlap import Layout, census, predict
from streaming_transport import Opcode, command


def histograms(g):
    for h in range(g+1):
        for b in range(g+1-h):
            for a in range(g+1-h-b):
                yield h, b, a, g-h-b-a


class Overlap(unittest.TestCase):
    def check(self, layout, left, right, lags, *, cables=(0, 0), reader="B", wrong=None):
        model = predict(layout, left, right, lags, reader, cables)
        true = census(left, right)
        bills = tuple(sum(i < model.origin for i in group) for group in model.hits)
        self.assertEqual(bills, layout.bills(true))
        falls = tuple(t-model.origin for t in model.falls)
        value = layout.read(len(left[0]), *falls)
        if wrong is None:
            self.assertEqual(falls, layout.stops(true, max(lags[:len(left)]), cables[0]))
            self.assertEqual(value, true)
        else:
            self.assertEqual(value, wrong)
            self.assertNotEqual(value, true)
        return falls

    def test_small_algebra(self):
        for layout in (Layout(2), Layout(2, False), Layout(3), Layout(3, False, 5)):
            # Enumerate the entire layer immediately below and at each first alias.
            g = layout.alias-1
            for bins in histograms(g):
                self.assertEqual(layout.unpack(g, *layout.bills(bins)), bins)
            layer = list(histograms(g+1))
            self.assertLess(len({layout.bills(v) for v in layer}), len(layer))

    def test_all_private_pairs(self):
        # Four members, two slots, every position-specific veto and launch phase.
        for layout in (Layout(2), Layout(2, False, 5)):
            for rows in product(("00", "01", "10", "11"), repeat=4):
                for lags in product(range(2), repeat=4):
                    self.check(layout, rows[:2], rows[2:], lags)

    def test_width_and_skew(self):
        # Each possible slot followed by every possible slot.
        left = "".join(str(a)+str(c) for a, b, c, d in product(range(2), repeat=4))
        right = "".join(str(b)+str(d) for a, b, c, d in product(range(2), repeat=4))
        for short, p, hi in ((True, 4, 63), (False, 4, 63), (False, 5, 50)):
            for n in range(2, hi+1):
                layout = Layout(n, short, p)
                g = min(layout.capacity, len(left))
                rows = (left[:g], "1"*g), (right[:g], "1"*g)
                lags = ((0,)*4,) if not short and p == 4 else (
                    (0, 1, 0, 1), (1, 1, 0, 0), (0, 0, 1, 1), (1, 0, 1, 0))
                for skew in lags:
                    self.check(layout, *rows, skew, cables=(p-1, 1))
            with self.assertRaises(RuntimeError):
                Layout(hi+1, short, p)

    def test_one_edit(self):
        a, edit, b = pins.panel()
        self.assertEqual(sum(x != y for x, y in zip("".join(a), "".join(edit), strict=True)), 1)
        self.assertEqual(census(a, b), (17, 17, 16, 16))
        self.assertEqual(census(edit, b), (18, 16, 16, 16))
        for left in (a, edit):
            self.check(Layout(6), left, b, (0, 1)*16)

    def test_exact_alias(self):
        for n in (2, 3, 7, 32, 63):
            code = Layout(n)
            one = n*(n+1), 0, 0, n*n-n-1
            two = 0, n*n-1, n*n, 0
            self.assertEqual(sum(one), code.alias)
            self.assertEqual(sum(two), code.alias)
            self.assertEqual(code.bills(one), code.bills(two))
            with self.assertRaises(RuntimeError):
                code.unpack(code.alias, *code.bills(one))
            rng = Random(n)
            g = code.alias-1
            for _ in range(1000):
                i, j, k = sorted(rng.randrange(g+1) for _ in range(3))
                bins = i, j-i, k-j, g-k
                self.assertEqual(code.unpack(g, *code.bills(bins)), bins)
            if n == 32:
                self.assertEqual(code.credits(1985), (65506, 63521))
                with self.assertRaises(RuntimeError):
                    code.credits(1986)
        self.assertEqual(max(Layout(n).capacity for n in range(2, 64)), 1985)

    def test_far_pair(self):
        a, b = pins.opposite()
        self.assertEqual(census(*a), (1023, 0, 0, 962))
        self.assertEqual(census(*b), (0, 991, 992, 2))
        first = self.check(Layout(32), *a, (0, 0))
        other = self.check(Layout(32), *b, (0, 0))
        self.assertEqual(other, (first[0], first[1]+4))
        self.assertEqual(self.check(Layout(32), *a, (0, 0), cables=(4, 0), wrong=census(*b)), other)

    def test_reader_and_link_controls(self):
        rows = ("011",), ("100",)
        c, e = self.check(Layout(2), *rows, (1, 0))
        self.assertEqual(self.check(Layout(2), *rows, (1, 0), reader="A", wrong=(3, 0, 0, 0)),
                         (c, e-4))
        for gap in range(5):
            self.check(Layout(2), ("111",), ("111",), (0, 0), cables=(gap, 0),
                       wrong=(0, 1, 2, 0) if gap == 4 else None)

    def test_pair_comparison(self):
        def report(value, offset=0, opcode=Opcode.EXCHANGE64):
            frame = command(9, opcode, tag=1, tx_offset=offset, data=value).packet
            return dict(programs=[1], packets=[2], boot=[0], release=10, wall=20,
                        credits=(5, 4), reader=0, lags=(0,), cables=(0, 0),
                        answer=value, frames=[[(1, frame)]])
        pins.paired(report(1), report(0))
        with self.assertRaisesRegex(RuntimeError, "control fields"):
            pins.paired(report(1), report(0, 64))
        with self.assertRaisesRegex(RuntimeError, "control fields"):
            pins.paired(report(1), report(0, opcode=Opcode.EXCHANGE32))

    def test_impossible_read(self):
        with self.assertRaises(RuntimeError):
            Layout(3).read(7, 0, 9)
        with self.assertRaises(RuntimeError):
            Layout(3).unpack(1, 1, 0)
        with self.assertRaises(RuntimeError):
            Layout(1)


if __name__ == "__main__":
    unittest.main()
