import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import address_pins as ap


class Address(unittest.TestCase):
    def check(self, board):
        p = board.predict(board.release)
        k = sum(board.grid.full(board.word))
        self.assertEqual(p.bit, board.table.values[k])
        self.assertEqual(p.stops[board.reader], p.at+4)
        self.assertIn(p.at-p.stops[0], (1, 2))
        self.assertEqual(p.pins[0][p.stops[0]] & 2, 2)
        self.assertTrue(all(x == 0 for x in p.pins[0][p.stops[0]+1:]))
        return p.at

    def test_private_and_solid(self):
        for n in range(1, 6):
            g = ap.Grid(n, 1, 1)
            for values in product((False, True), repeat=n+1):
                local = ap.private(g, values)
                shared = ap.runs(g, values)
                self.assertEqual(len(local.sources), n+1)
                self.assertEqual(len(shared.sources),
                                 sum(not v and (j == 0 or values[j-1])
                                     for j, v in enumerate(values)))
                for delay in ("early", "late"):
                    for k in range(n+1):
                        word = (1 << k)-1
                        a = self.check(ap.Board(g, word, local, delay))
                        b = self.check(ap.Board(g, word, shared, delay))
                        self.assertEqual(a, b)

    def test_all_taps(self):
        g = ap.Grid(1, 1, 1)
        for word in range(2):
            for table in ((True, False), (False, True)):
                board = ap.Board(g, word, ap.private(g, table), "early")
                base = board.wires
                taps = sum(len(net) for pair in base for net in pair)
                self.assertEqual(taps, 7)
                observed = set()
                for mask in product((0, 1), repeat=taps):
                    choices = iter(mask)
                    board.wires = [tuple(tuple(replace(tap, delay=next(choices)) for tap in net)
                                         for net in pair) for pair in base]
                    board.base.wires = board.wires[:board.reader]
                    observed.add(self.check(board))
                first = g.tail+word*g.stride+5
                self.assertEqual(observed, {first, first+1, first+2})

    def test_fixed_commands(self):
        rng = Random(4381)
        for g in (ap.Grid(8, 1, 1), ap.Grid(10, 24, 2), ap.Grid(5, 42, 1)):
            reference = None
            for a, b, d in product((0, 2, g.plans+1), (0, 3, g.plans+1), range(2)):
                table = ap.limits(g, a, b) & ap.batch(g, 2, d)
                word = rng.getrandbits(g.size)
                board = ap.Board(g, word, table, rng.randrange(10000))
                self.check(board)
                k = sum(g.full(word))
                self.assertEqual(table.values[k], a <= k < b and k % 2 == d)
                ports, hosts = board.program()
                signature = ([x.words for x in ports],
                             [[q.packet for _, q, _ in h.frames] for h in hosts],
                             board.release)
                if reference is None:
                    reference = signature
                self.assertEqual(signature, reference)

    def test_moduli(self):
        g = ap.Grid(28, 1, 1)
        for m in range(2, 2+257//g.stride):
            for r in range(m):
                t = ap.batch(g, m, r)
                for mode in ("early", "late"):
                    self.check(ap.Board(g, (1 << min(r, g.plans))-1, t, mode))
                self.assertEqual(len(t.sources), 1)
                self.assertEqual(t.values, tuple(j % m == r for j in range(g.plans+1)))

    def test_one_too_late(self):
        g = ap.Grid(2, 2, 1)
        t = ap.private(g, (True, False, True))
        ok, bad = (ap.Board(g, 3, t, mode) for mode in ("edge", "beyond"))
        self.assertEqual([(x, y) for pair1, pair2 in zip(ok.wires, bad.wires, strict=True)
                          for n1, n2 in zip(pair1, pair2, strict=True)
                          for x, y in zip(n1, n2, strict=True) if x != y],
                         [(ap.bank.Tap(0, 1, 1), ap.bank.Tap(0, 1, 2))])
        p, q = (b.predict(b.release) for b in (ok, bad))
        self.assertEqual((p.bit, q.bit), (False, True))
        self.assertEqual(p.at+1, q.at)

    def test_inputs(self):
        g = ap.Grid(2, 42, 1)
        for size, remainder in ((1, 0), (3, 1), (2, -1), (2, 2)):
            with self.assertRaises(RuntimeError):
                ap.batch(g, size, remainder)
        with self.assertRaises(RuntimeError):
            ap.limits(g, 1, 4)
        with self.assertRaises(RuntimeError):
            ap.private(g, (True,))
        with self.assertRaises(RuntimeError):
            ap.Board(g, 0, ap.Table((True,)*3, (ap.Pulse(91),), 102), 0)


if __name__ == "__main__":
    unittest.main()
