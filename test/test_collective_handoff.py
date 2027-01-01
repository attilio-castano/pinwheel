import sys
import unittest
from dataclasses import replace
from itertools import product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.handoff import Lookup, fault_case, fixed_price, labels, panel, width
from collective.inhibition import live, resolve
from collective.inhibition_raw import simulate


class Handoff(unittest.TestCase):
    def test_codes(self):
        for q in (1, 2, 3, 4, 16, 252, 253, 300):
            m = width(q)
            self.assertLessEqual(q, comb(m, m//2))
            if q > 1:
                self.assertGreater(q, comb(m-1, (m-1)//2))
            code = labels(q)
            self.assertEqual(len(set(code)), q)
            self.assertEqual(tuple(sorted(code)), code)
            self.assertTrue(all(sum(x) == m//2 for x in code))
        self.assertEqual(labels(252)[0], (0,)*5+(1,)*5)
        self.assertEqual(labels(252)[-1], (1,)*5+(0,)*5)
        self.assertEqual((width(252), width(253)), (10, 11))

    def test_small(self):
        ticks = 0
        for q, d in ((1, 3), (2, 3), (3, 2)):
            for tables in product(product(range(q), repeat=q), repeat=d):
                for start in range(q):
                    probes = (range(d*width(q)) if q < 3 else
                              (sum(tables[0]) % (d*width(q)),))
                    for j in probes:
                        i, k = divmod(j, width(q))
                        lookup = Lookup(start, tables, i, k)
                        tapes, raw = lookup.verify()
                        x = start
                        for f in tables[:i+1]:
                            x = f[x]
                        answer = labels(q)[x][k]
                        self.assertEqual(raw[i % 2].exported, answer)
                        self.assertEqual(raw[1-i % 2].exported, 0)
                        ticks += (4*q+2)*tapes[0].close
        self.assertLess(ticks, 15_000_000)

    def test_break_reverse(self):
        for early in (False, True):
            lookup, tapes, at = fault_case(early)
            good, trials = lookup.verify()
            self.assertEqual([j for j, (a, b) in enumerate(
                zip(good[1].strobe, tapes[1].strobe, strict=True)) if a != b], [at])
            bad = simulate(*tapes)
            self.assertEqual(sum(t.exported for t in trials), int(not early))
            self.assertEqual(sum(t.exported for t in bad), int(early))
            row = resolve(*tapes)[0]
            self.assertEqual(live(row[at].phase), 3 if early else 1)

    def test_query_cost(self):
        fs = panel()
        self.assertTrue(all(len(set(t)) == 252 for t in fs[:-1]))
        self.assertLess(len(set(fs[-1])), 252)
        a = Lookup(0, fs, 15, 0)
        b = replace(a, start=1)
        self.assertTrue(all(x != y for x, y in zip(a.path(), b.path(), strict=True)))
        ta, ra = a.verify()
        tb, rb = b.verify()
        self.assertEqual(sum(t.exported for t in ra), 0)
        self.assertEqual(sum(t.exported for t in rb), 1)
        for u, v in zip(ta, tb, strict=True):
            self.assertEqual((u.active, u.period, u.clear, u.close), (170, 2052, 2746, 4794))
            self.assertEqual((u.strobe, u.select), (v.strobe, v.select))
            self.assertTrue(all(u.private(i) == v.private(i) for i in range(252)))
        self.assertEqual([j for j, (x, y) in enumerate(
            zip(ta[1].request, tb[1].request, strict=True)) if x != y], [12, 15])
        self.assertEqual(fixed_price(252, 16), 26791)
        self.assertLess(4*6115, fixed_price(252, 16))
        self.assertLess(2*(4*252+2)*ta[0].close, 10_000_000)

    def test_constraints(self):
        for args in ((2, ((0, 1),), 0, 1), (0, (), 0, 0), (0, ((0,),), 0, 1),
                     (0, ((1,),), 0, 0), (0, ((0,),), 1, 0), (0, ((0, 1),)*8191, 0, 0)):
            with self.assertRaises(RuntimeError):
                Lookup(*args)
