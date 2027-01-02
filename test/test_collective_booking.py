"""Small direct replays of the scheduling and inverse problems."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from collective import booking
from collective.booking_maps import Summary, identity, summarize
from collective.booking_pins import EXAMPLE, distribute
from collective.booking_search import direct, survey


class Schedule(unittest.TestCase):
    def observed(self, days, s):
        p = booking.Plan(len(days[0]), s)
        n = len(days)
        score, choices = booking.first(days)
        self.assertEqual(booking.optimum(days), score)
        x, hits, g, stop = p.trace(days)
        self.assertEqual(p.read(n, len(x), stop), score)
        self.assertEqual(sum(t < len(x) for t in hits), 1+n+score//p.stages)
        result = booking.bookings(choices, p.m)
        self.assertEqual(len(result[0]), score//p.stages)
        for delay in range(s):
            rx = "0"*(1+p.m)+"".join(str(g[p.date+p.symbol*j-delay]) for j in range(n*p.m))
            self.assertEqual(p.selected(n, rx), choices)
            self.assertEqual(p.cross_check(n, rx, score), result)
        return result

    def test_example(self):
        self.assertEqual(booking.approvals(distribute(EXAMPLE, 4)), EXAMPLE)
        self.assertEqual(self.observed(EXAMPLE, 4), (((1, 4, 6), (7, 9, 12), (13, 15, 19)), (20,)))
        p = booking.Plan(3)
        self.assertEqual(p.tx(EXAMPLE)[:10], "0100101010")
        self.assertEqual(p.delay(22, 17), 49)
        for delta in (-1, 1):
            x, _, _, t = p.trace(EXAMPLE, load_delta=delta)
            self.assertEqual(p.read(22, len(x), t), 17-5*delta)

    def test_all(self):
        for m, n in ((2, 6), (3, 4), (4, 3)):
            dates = ["".join(w) for w in product("01", repeat=m)]
            for row in product(dates, repeat=n):
                self.observed(row, 4)

    def test_wide(self):
        rnd = Random(17)
        for m, s in ((2, 2), (3, 5), (5, 8), (33, 4), (65, 2)):
            for n in (1, 5, 64, 191):
                self.observed(tuple("".join(rnd.choices("01", k=m)) for _ in range(n)), s)

    def test_stamps(self):
        for s, late, radius in ((5, 0, 1), (8, 1, 1), (12, 3, 2)):
            p = booking.Plan(3, s)
            for score in range(23):
                expected = p.delay(22, score)
                for a, b in product(range(-radius, radius+1), repeat=2):
                    for d in range(late+1):
                        self.assertEqual(p.read(22, 10+a, 10+expected+d+b, radius, late), score)
        p = booking.Plan(3)
        delta = p.latest(22)
        self.assertEqual(delta-2, p.delay(22, 1)+2)
        with self.assertRaises(RuntimeError):
            p.read(22, 0, delta-2, radius=1)
        with self.assertRaises(RuntimeError):
            p.read(22, 0, delta-1)

    def test_limits(self):
        for m, s in ((1, 4), (34, 4), (66, 2), (3, 1)):
            with self.assertRaises(RuntimeError):
                booking.Plan(m, s)
        with self.assertRaises(RuntimeError):
            booking.Plan(2).tx(("11",)*32767)
        with self.assertRaises(RuntimeError):
            booking.approvals((("11",), ("111",)))
        with self.assertRaises(RuntimeError):
            booking.Plan(2).cross_check(1, "00010", 1)
        with self.assertRaises(RuntimeError):
            booking.Plan(2).cross_check(1, "00001", 0)


class Compiler(unittest.TestCase):
    def test_order(self):
        a, b = summarize(EXAMPLE[:11]), summarize(EXAMPLE[11:])
        self.assertEqual(a.then(b), summarize(EXAMPLE))
        self.assertNotEqual(a.then(b), b.then(a))
        self.assertEqual(a.then(b).values, (17, 19, 19, 19, 22))
        self.assertEqual(a.then(b).lengths(), (18, None))
        f = a.then(b).shortest()
        self.assertEqual(f.shift(3), a.then(b))
        self.assertEqual(tuple(f.compile()), ("001", "110", "000"))
        for x in range(-10, 31):
            self.assertEqual(a.then(b)(x), b(a(x)))

    def test_small(self):
        self.assertEqual(direct(3, 7), [1, 4, 12, 21, 30, 39, 48, 57])
        self.assertEqual(direct(5, 4), [1, 8, 48, 136, 245])
        self.assertEqual(survey(5)["longest_shortest"], {1: 9, 2: 9, 3: 8, 4: 8, 5: 4})

    def test_transient(self):
        f = Summary((2, 2, 4, 5, 6, 7, 8, 8, 8))
        self.assertEqual(f.rank, 6)
        self.assertEqual(f.lengths(), (2, 2))
        self.assertEqual(f.shift(1).lengths(), (11, 23))
        self.assertEqual(f.shift(2).lengths(), (20, 47))
        for b in range(3):
            g = f.shift(b)
            lo, hi = g.lengths()
            for n in range(lo, hi+1):
                self.assertEqual(summarize(tuple(g.compile(n))), g)
            with self.assertRaises(RuntimeError):
                tuple(g.compile(hi+1))

    def test_padding(self):
        self.assertEqual(summarize((), 3), identity(3))
        with self.assertRaises(RuntimeError):
            identity(3).padded(3)
        self.assertEqual(identity(3).padded(5), identity(3).shift(1))
        for k in (3, 5, 7, 17, 65):
            f = Summary((1, 1)+(k+1,)*(k-2))
            self.assertFalse(f.allows(f.distance))
            self.assertEqual(f.shortest().distance, 2*k-1)
            self.assertEqual(summarize(tuple(f.shortest().compile())).normal(), f)
        for invalid in ((0, 1), (2, 1, 2), (0, 1, 4)):
            with self.assertRaises(RuntimeError):
                Summary(invalid)


if __name__ == "__main__":
    unittest.main()
