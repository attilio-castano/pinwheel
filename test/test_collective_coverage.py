"""Coverage from independent skill lists using only two completion timestamps."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import coverage as c, coverage_fold, drain, feedback
from collective.coverage_pins import roster
from collective.ring import Ring
from collective.runs import common


class Coverage(unittest.TestCase):
    def test_closing_words(self):
        rows = coverage_fold.audit()
        self.assertEqual([r["length"] for r in rows], [18, None, 18, None])
        self.assertEqual(rows[2]["options"], [("011101100111101000", -1)])
        for row in rows:
            self.assertEqual((row["supplied"], row["absent"], row["price"]),
                             ("000", "100", (2, 1)))

    def direct(self, rows):
        word = common(tuple(map(c.encode, rows)))
        endpoint, _, prices = Ring(1).counted(word[1:], feedback.FIRST)
        sizes = c.shape(rows[0])
        result = c.reference(rows)
        n, (left, right) = c.cost(sizes)
        self.assertEqual(len(word), n)
        self.assertEqual(prices, c.matches(sizes, result))
        self.assertEqual(endpoint, feedback.PHASES[result[-1]])
        stops = drain.ROWS[result[-1]].delays(left-prices[0], right-prices[1])
        self.assertEqual(stops, c.delays(len(sizes), *result))
        self.assertEqual(c.decode(len(sizes), *stops), result)
        return stops

    def test_senders(self):
        for values in product("01", repeat=9):
            rows = tuple(("".join(values[i:i+2]), values[i+2]) for i in (0, 3, 6))
            self.direct(rows)
        base = roster("11000111")
        self.assertEqual(self.direct(base), (53, 64))
        self.assertEqual(self.direct(base[::-1]+base[:1]), (53, 64))
        self.assertEqual(self.direct(roster("11000110")), (53, 69))
        self.assertEqual(self.direct(roster("10100111")), (47, 63))
        self.assertEqual(self.direct((("",),)), (23, 28))

    def test_alternations(self):
        for k in range(1, 9):
            for letters in product(("111", "101"), repeat=k):
                self.direct((letters,))

    def test_timestamps(self):
        for k in range(1, 23):
            for n in range(k+1):
                for r in range(int(n > 0), n+1):
                    for last in range(2):
                        if not c.valid(k, n, r, last):
                            continue
                        x, y = c.delays(k, n, r, last)
                        self.assertLessEqual(max(x, y), c.latest(k))
                        self.assertEqual(c.completed(x, y), r-last)
                        self.assertEqual(set(c.perturbations(k, -13, x-13, y-13)), {(n, r, last)})
        self.assertEqual(c.delays(4, 0, 0, 0)[1], c.latest(4))
        with self.assertRaises(RuntimeError):
            c.observed(3, 0, 0, 0)

    def test_two_tick_alias(self):
        # At two ticks of timestamp error, 1100 and 1010 admit one report.
        report = 1, 34, 46
        for truth, origin in (((2, 1, 0), 0), ((2, 2, 0), 3)):
            x, y = c.delays(4, *truth)
            times = origin, x+origin, y+origin
            self.assertLessEqual(max(abs(a-b) for a, b in zip(report, times, strict=True)), 2)

    def test_limits(self):
        self.assertEqual(c.cost((21840,))[0], 65535)
        self.assertEqual(c.cost((0,)*3641)[0], 65535)
        for bad in ((21841,), (0,)*3642, (-1,), (True,), ()):
            with self.assertRaises(RuntimeError):
                c.cost(bad)
        with self.assertRaises(RuntimeError):
            c.reference((("11", "0"), ("1", "10")))


if __name__ == "__main__":
    unittest.main()
