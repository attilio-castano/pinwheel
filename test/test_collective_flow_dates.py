"""Compare the date compiler against direct prefix partitions and small tables."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.flow_dates import Date, Gap, arrange, first_free
from collective.flow_date_table import Specification


def prefix_ok(rows, delay):
    """Through each clock tick identical inputs must give identical outputs so far."""
    for t in range(max(v for _, v in rows)+delay+1):
        seen = {}
        for r, v in rows:
            sig = tuple(x if x <= t else None for x in r)
            out = v if v+delay <= t else None
            if out != seen.setdefault(sig, out):
                return False
    return True


class DateLanguage(unittest.TestCase):
    def test_shared_connection(self):
        a, b = Date("oven", 3), Date("press", 3)
        step = first_free(a, b, b)
        answer = first_free(step, b, 0)
        p = arrange(answer)
        self.assertEqual((p.depth, p.nets, len(p.units)), (2, 3, 6))
        self.assertEqual(p.evaluate({"oven": 1, "press": 0})[-1], 1)
        self.assertEqual(sum(u.term == b for u in p.units), 2)
        for x, y in product(range(4), repeat=2):
            least = lambda s: min(set(range(5))-s)
            self.assertEqual(p.evaluate({"oven": x, "press": y})[-1],
                             least({least({x, y}), y, 0}))

    def test_pads(self):
        a = Date("a", 4)
        step = first_free(a, 1)
        group = [first_free(step, i) for i in range(7)]
        p = arrange(first_free(*group))
        copies = [u for u in p.units if u.term is step]
        self.assertEqual(sorted(u.outputs for u in copies), [1, 3, 3])
        self.assertEqual(len({u.inputs for u in copies}), 1)
        self.assertEqual(sum(u.term == a for u in p.units), 1)
        self.assertEqual(p.nets, 10)
        broken = replace(p.units[-1], inputs=p.units[-1].inputs[::-1])
        with self.assertRaisesRegex(RuntimeError, "Unaligned"):
            replace(p, units=p.units[:-1]+(broken,)).check()

    def test_controls(self):
        a, b = Date("A", 1), Date("A", 0)
        for t in (-1, True, None, 1.5, (0,), "A"):
            with self.subTest(t=t), self.assertRaises(RuntimeError):
                first_free(0, t)
        with self.assertRaises(RuntimeError):
            arrange(first_free(a, b))
        with self.assertRaises(RuntimeError):
            Gap((a, a))
        for bad in ({}, {"A": 2}, {"A": False}, {"A": 1, "B": 0}):
            with self.assertRaises(RuntimeError):
                arrange(a).evaluate(bad)
        with self.assertRaisesRegex(RuntimeError, "Equal inputs"):
            Specification((a,), (((1,), 0), ((1,), 1))).compile()
        self.assertEqual(arrange(first_free()).evaluate({}), (0,))
        self.assertEqual(Specification((), (((), 2),)).verify().evaluate({})[-1], 2)

    def test_delay(self):
        for end in range(1, 9):
            q = Specification((Date("x", end),), (((end-1,), 0), ((end,), 1)))
            self.assertEqual(q.minimum(), end-1)
            q.verify()
            q.verify(end+1)
            with self.assertRaisesRegex(RuntimeError, "distinguishing"):
                q.compile(end-2)

    def test_scratch(self):
        for k in range(6):
            end = k+1
            q = Specification((Date("x", end), Date("y", end)),
                              (((end, end), k), ((k, end), end), ((end, k), end)))
            self.assertEqual(q.minimum(), 0)
            p = q.verify()
            self.assertEqual(max(len(u.inputs) for u in p.units), end+1)
            self.assertEqual(max(max(p.evaluate({"x": i, "y": j})) for (i, j), _ in q.rows), end+1)

    def test_all_three_binary_signals(self):
        names = tuple(Date(x, 1) for x in "abc")
        for outputs in product(range(2), repeat=8):
            data = tuple(zip(product(range(2), repeat=3), outputs, strict=True))
            q = Specification(names, data)
            self.assertTrue(prefix_ok(data, 0))
            self.assertEqual(q.minimum(), 0)
            q.verify()

    def test_partial_and_correlated(self):
        names = (Date("x", 3), Date("y", 3))
        for outputs in product((0, 1, 2), repeat=4):
            data = tuple(zip(((0, 1), (1, 3), (2, 1), (2, 2)), outputs, strict=True))
            q = Specification(names, data)
            delay = next(i for i in range(4) if prefix_ok(data, i))
            self.assertEqual(q.minimum(), delay)
            q.verify()
