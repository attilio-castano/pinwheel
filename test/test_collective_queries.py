import sys
import unittest
from itertools import product
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import queries as q


class Questions(unittest.TestCase):
    def test_continuations_and_minima(self):
        layout = q.Layout(2, 2, 1)
        sheets = [layout.pack((p[:2], p[2:])) for p in product((-1, 0, 1), repeat=4)]
        self.assertEqual(len(set(sheets)), 81)
        for table in product((0, 1), repeat=4):
            family = q.analyze(table)
            price = q.prices(family, 2, 1)
            reduced = {s: layout.trim(family, s) for s in sheets}
            classes = {}
            for s in sheets:
                column = tuple(table[layout.failure(s & t)] for t in sheets)
                self.assertEqual(classes.setdefault(column, reduced[s]), reduced[s])
                self.assertEqual(table[layout.failure(s)], table[layout.failure(reduced[s])])
            self.assertEqual(len(classes), len(set(reduced.values())))
            for timed, count in ((False, price.binary), (True, price.timed)):
                wires = list(layout.wires(family, timed=timed))
                self.assertEqual(len(wires), count)
                words = {s: q.read(wires, s) for s in sheets}
                for s, w in words.items():
                    self.assertEqual(q.decode(wires, w), reduced[s])
                    self.assertEqual(w, words[reduced[s]])
                    for t, v in words.items():
                        self.assertEqual(tuple(map(min, w, v)), words[s & t])

    def test_composition(self):
        tables = tuple(product((0, 1), repeat=4))
        for f, g in product(tables, repeat=2):
            self.assertEqual(q.combine(q.analyze(f), q.analyze(g)), q.analyze(tuple(zip(f, g))))
        prefix = q.analyze(tuple(next((j for j in range(4) if not p >> j & 1), 4) for p in range(16)))
        self.assertEqual(prefix, ((1, 1), (3, 2), (7, 4), (15, 8)))
        all_rows = q.analyze(tuple(range(16)))
        self.assertEqual(q.combine(all_rows, prefix), all_rows)
        self.assertEqual(q.analyze(tuple(i.bit_count() for i in range(16))), all_rows)
        self.assertEqual(q.prices(prefix, 2, 3), q.Prices(120, 90, 32, 24))

    def test_realization(self):
        for flags in product((0, 1), repeat=7):
            family = q.basis(i for i, b in enumerate(flags, 1) if b)
            self.assertEqual(q.analyze(q.realize(3, family)), family)

    def test_thresholds(self):
        for n in range(1, 7):
            for k, m in ((2, 1), (3, 2), (8, 3)):
                costs = []
                for quota in range(1, n+1):
                    p, bits = q.threshold(n, k, m, quota)
                    family = q.analyze(tuple(s.bit_count()+quota <= n for s in range(1 << n)))
                    self.assertEqual(q.prices(family, k, m), p)
                    self.assertEqual(len(family), comb(n, quota-1))
                    states = sum(((1+2**m)**k-1)**s.bit_count()
                                 for s in range(1 << n) if q.covered(family, s) == s)
                    self.assertEqual((states-1).bit_length(), bits)
                    costs.append(p)
                hardest = costs[q.hardest(n, k)-1]
                self.assertEqual(max(p.binary for p in costs), hardest.binary)
                self.assertEqual(max(p.timed for p in costs), hardest.timed)
        for k, quota, bits in ((8, 57, 9511), (12, 40, 14266)):
            self.assertEqual(q.hardest(512, k), quota)
            self.assertEqual(q.threshold(512, k, 2, quota)[1], bits)

    def test_malformed(self):
        with self.assertRaises(RuntimeError):
            q.analyze((False, True, False))
        with self.assertRaises(RuntimeError):
            q.threshold(5, 2, 1, 6)
        with self.assertRaises(RuntimeError):
            q.Layout(1, 1, 2).pack(((4,),))
        with self.assertRaises(RuntimeError):
            q.decode([q.Wire(1, 0)], [2])


if __name__ == "__main__":
    unittest.main()
