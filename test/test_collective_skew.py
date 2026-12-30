import sys
import unittest
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import options, skew_pins as pins


class Skew(unittest.TestCase):
    def simulate(self, p, delay):
        rx = pins.readers(p)
        wires, nets = pins.layout(p, rx, delay)
        self.assertEqual(nets, 3*p.k+2)
        _, _, last = pins.times(p)
        _, events, stops, replies = pins.predicted(p, rx, wires, last+16)
        return rx, events, stops, replies

    def check(self, p, kind):
        rx, events, stops, replies = self.simulate(p, pins.lag(kind))
        a, b = pins.validate(p, rx, events, stops, replies)
        self.assertEqual(a+b, (p.n+1)*(3*p.k+p.copies))
        if kind == "early":
            self.assertEqual(b, 0)
        if kind == "late":
            self.assertEqual(a, 0)
        first = next(iter(p.answers()), p.n)
        echo = len(rx)+3*p.k
        for i in range(echo, echo+p.copies):
            results = tuple(pins.decode(p.n, p.k, p.owners, stops[i], replies))
            self.assertEqual(len(results), p.owners)
            self.assertEqual(len(set(results)), 1)
            j, word = results[0]
            self.assertEqual(first, j)
            if j < p.n:
                self.assertTrue(p.check(j, word))
                self.assertEqual(word, "".join("1" if all(x in (2, 3) for x in col) else "0"
                                               for col in p.cells(j)))
            else:
                self.assertIsNone(word)

    def test_all_pairs(self):
        for pair in product(range(-1, 4), repeat=2):
            p = options.singleton(*pair)
            for mode in ("early", "late", "edge", 2764):
                self.check(p, mode)

    def test_independent_delays(self):
        rng = Random(981)
        for owners, k, n in product((1, 2, 3), (1, 2, 5, 8), (1, 2, 5, 33)):
            p = options.Program(tuple(tuple(tuple(rng.randrange(-1, 4) for _ in range(k))
                                            for _ in range(n)) for _ in range(owners)))
            for _ in range(4):
                self.check(p, rng.randrange(1 << 20))

    def test_each_boundary(self):
        for j in range(13):
            pairs = [(1, 2)]*12
            if j < len(pairs):
                pairs[j] = (2, 3)
            p = options.Program(tuple(tuple((mask,) for mask in part)
                                      for part in zip(*pairs, strict=True)))
            for mode in ("edge", "late", j+4437):
                self.check(p, mode)

    def test_grant_margin(self):
        p = options.singleton(1, 1)
        a, good, _, _ = self.simulate(p, pins.lag("edge"))
        rx, failed, stops, replies = self.simulate(p, pins.lag("beyond"))
        self.assertEqual(a, rx)
        self.assertEqual(good[0][0], failed[0][0])
        self.assertEqual(good[2][0], 377)
        self.assertEqual(failed[2][0], 358)
        with self.assertRaises(RuntimeError):
            pins.validate(p, rx, failed, stops, replies)
        self.assertEqual(tuple(pins.decode(1, 1, 2, stops[len(rx)+3], replies)), ((1, None),)*2)

    def test_plans(self):
        for p in (options.example(win=True), pins.extended()):
            self.assertEqual(p.answers(), (347,))
            self.check(p, 7001)
            rx = pins.readers(p)
            self.assertEqual(len(rx), 4*p.k)
            ports, hosts = pins.program(p, rx)
            self.assertEqual(len(ports), 63 if p.k == 8 else 93)
            self.assertEqual(max(h.end for h in hosts), 11884)

    def test_bad_timestamps(self):
        for d in (-1, 2, 9, 20):
            with self.assertRaises(RuntimeError):
                list(pins.decode(1, 1, 2, pins.T+pins.STEP+17+d, (None, None, "11", "11")))


if __name__ == "__main__":
    unittest.main()
