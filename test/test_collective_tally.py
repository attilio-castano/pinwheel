import sys
import unittest
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import tally_pins as pins
from collective.sample_line import drive
from collective.tally import Tally, census, expand, predict


def prices(masks):
    """Run both guards from zero using each of the four possible slots."""
    table = []
    for x in "HBA-":
        raw = drive(expand(masks, x), 0, 4*len(masks))
        item = []
        for step in (4, 8):
            q = count = 0
            for b in raw:
                if q:
                    q -= 1
                elif b:
                    count += 1
                    q = step-1
            if q:
                raise AssertionError("Missing reset")
            item.append(count)
        table.append(tuple(item))
    return tuple(table)


def distinct(table, g):
    values = {(0, 0)}
    for _ in range(g):
        values = {(c+x, e+y) for c, e in values for x, y in table}
    return len(values) == (g+1)*(g+2)*(g+3)//6


def check(layout, rows, lags):
    expected = census(rows)
    g = sum(expected)
    words = [expand(layout.masks, row) for row in rows]
    model = predict(layout, g, words, lags)
    return model.relative, tuple(sum(j < model.origin for j in hits) for hits in model.hits)


class OneLine(unittest.TestCase):
    def verify(self, code, rows, lags):
        expected = census(rows)
        dates, bills = check(code, rows, lags)
        self.assertEqual(bills, code.bills(expected))
        self.assertEqual(code.read(len(rows[0]), *dates), expected)
        for t, nom in zip(dates, code.stops(expected), strict=True):
            self.assertTrue(0 <= t-nom <= max(lags))
        return dates

    def test_all_masks(self):
        # Compare with all price tables reachable without the symmetry arguments.
        for width in (6, 7, 8):
            code = Tally(width//2, bool(width % 2))
            tables = {prices("".join(w)+"-") for w in product("-ABU", repeat=width-1)}
            self.assertIn(prices(code.masks), tables)
            self.assertTrue(distinct(prices(code.masks), code.alias-1))
            self.assertFalse(any(distinct(t, code.alias) for t in tables))

    def test_old_pattern(self):
        for n in range(3, 7):
            prior = prices("UA"*(n-2)+"UUB-")
            self.assertTrue(distinct(prior, n*(n-1)-2))
            self.assertFalse(distinct(prior, n*(n-1)-1))
            self.assertTrue(distinct(prices(Tally(n, False).masks), n*(n-1)-1))

    def test_layers(self):
        for n in range(3, 7):
            for odd in (False, True):
                code = Tally(n, odd)
                g = code.alias-1
                for h in range(g+1):
                    for b in range(g-h+1):
                        for a in range(g-h-b+1):
                            bins = h, b, a, g-h-b-a
                            self.assertEqual(code.read(g, *code.stops(bins)), bins)

    def test_alias(self):
        for n in (*range(3, 70), 210, 2310, 30030):
            for odd in (False, True):
                code = Tally(n, odd)
                if odd:
                    d = code.d
                    u = 0, 0, n*(n-1), n-d
                    v = d*(n-1), n*(n-d), 0, 0
                else:
                    u = 0, 0, n*(n-1), 0
                    v = n, (n-1)**2-n, 0, n-1
                self.assertEqual(sum(u), code.alias)
                self.assertEqual(sum(v), code.alias)
                self.assertEqual(code.bills(u), code.bills(v))
                with self.assertRaises(RuntimeError):
                    code.unpack(code.alias, *code.bills(u))
        self.assertEqual(Tally(30030, True).d, 17)

    def test_private_including_joint(self):
        for odd in (False, True):
            for a, b, c, d in product("HBA-", repeat=4):
                for lags in product(range(2), repeat=2):
                    self.verify(Tally(3, odd), (a+b, c+d), lags)
        rng = Random(1407)
        for n in range(3, 65):
            for odd in (False, True):
                code = Tally(n, odd)
                g = min(code.capacity, 17)
                rows = ["".join(rng.choices("HBA---", k=g)) for _ in range(3)]
                self.verify(code, rows, (1, 0, 1))

    def test_panel(self):
        a, b = pins.panel()
        self.assertEqual(census(a), (17, 17, 16, 16))
        self.assertEqual(census(b), (18, 16, 16, 16))
        for rows in a, b:
            self.verify(Tally(9, True), rows, (0, 1)*8)

    def test_one_extra_clock(self):
        code = Tally(3, True)
        rows = ("BAA", "B--")
        for lags in ((0, 0), (0, 1)):
            self.assertEqual(self.verify(code, rows, lags), (28, 16))
        self.assertEqual(self.verify(code, rows, (1, 1)), (29, 17))
        with self.assertRaisesRegex(RuntimeError, "Off-grid"):
            code.read(3, 29, 17, tolerance=0)
        times, bills = check(code, rows, (0, 2))
        self.assertEqual((times, bills), ((20, 16), (14, 8)))
        self.assertEqual(code.read(3, *times), (2, 1, 0, 0))

    def test_capacity(self):
        code = Tally(32, True)
        self.assertEqual((code.width, code.capacity, code.alias), (65, 1008, 1021))
        self.assertEqual(code.credits(1008), (64513, 32257))
        self.assertEqual(4*65*1008+code.deadline(1008), 520136)
        with self.assertRaises(RuntimeError):
            code.credits(1009)
        self.assertEqual(max(Tally(n, b).capacity for n in range(3, 100) for b in (False, True)
                             if (n, b) != (32, True)), 992)
        a, b = pins.opposite()
        self.assertEqual(census(a), (77, 768, 0, 163))
        self.assertEqual(census(b), (0, 0, 821, 187))
        c, e = self.verify(code, a, (0, 0))
        self.assertEqual(self.verify(code, b, (0, 0)), (c+4, e))

    def test_reject(self):
        with self.assertRaises(RuntimeError):
            Tally(2, True)
        with self.assertRaises(RuntimeError):
            census(("AX",))
        for bad in ((0, 8), (4, 0), (2, 8), (4, 80)):
            with self.assertRaises(RuntimeError):
                Tally(5, False).read(1, *bad)


if __name__ == "__main__":
    unittest.main()
