"""Differential timing, including independently changing sampled paths."""
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.relative import (baseline, deadline, decode, listener, sender,
                                 static, trace, verify)


class Relative(unittest.TestCase):
    def test_images(self):
        self.assertEqual(tuple(sender().words), (0x80400c01001, 2))
        self.assertEqual(tuple(listener().words), (0x403c000010000009, 2))

    def test_all_short(self):
        for n in range(1, 7):
            for bits in product("01", repeat=n):
                x = "".join(bits)
                rows = (x, "1"*n)
                for link in (0, 1):
                    paths = [(0, 1, link)]*n
                    wave = trace(rows, n, static(paths))
                    self.assertLessEqual(wave.stops[-1], deadline(n, n))
                    counts = verify(rows, wave)
                    self.assertEqual(counts[0], x.count("1"))
                    runs = x.split("0")
                    for j in range(n-1):
                        spacing = wave.stops[j+1]-wave.stops[j]
                        self.assertEqual(spacing, 4+link+5*sum(len(s)>j for s in runs))

    def test_varying(self):
        rng = Random(51743)
        for k in (1, 2, 7, 16, 47, 65, 149):
            for threshold in (0, 1, 3, 6, 15):
                rows = tuple("".join(str(int(rng.randrange(15) >= threshold)) for _ in range(k))
                             for _ in range(3))
                for delay in (lambda i, j, t: rng.randrange(2),
                              lambda i, j, t: (i+j+t) % 2,
                              lambda i, j, t: int(t % 5 == (i+j) % 5)):
                    wave = trace(rows, min(12, k), delay)
                    verify(rows, wave)

    def test_controls(self):
        rows = ("1111111", "0011000")
        d = static(((0, 0, 0), (2, 0, 0), (0, 0, 0)))
        illegal = trace(rows, 3, d, margin=8)
        self.assertEqual(decode(7, illegal.stops), (2, 0, 0))
        with self.assertRaises(RuntimeError):
            verify(rows, illegal)
        short = ("1110111", "1111101")
        d = static(((1, 1, 0), (0, 0, 1), (0, 0, 0)))
        self.assertEqual(verify(short, trace(short, 3, d)), (5, 2, 1))
        earlier = trace(short, 3, d, narrow=True)
        self.assertEqual(decode(7, earlier.stops), (5, 3, 2))
        with self.assertRaises(RuntimeError):
            decode(7, (baseline(7)-2,))
