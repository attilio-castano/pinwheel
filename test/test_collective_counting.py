"""Intersection size from a BUSY edge. No simulator needed."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.counting import (BEGIN, BOOT, Paths, common, deadline, decode, fixed,
                                 fixed_search, follow, image, predict, release, ticks)
from collective.count_pins import census
from collective.barrier_pins import arrival, origin, unpack


class IntersectionSize(unittest.TestCase):
    def test_program(self):
        self.assertEqual(image().words, (0x4004080420000001, 2))
        self.assertEqual(image().words, image(barrier=True).words)
        self.assertEqual(image(barrier=True).idle_enabled, 1)
        for r in (1, 2, 3, 4):
            rows = ("00", "01", "10", "11")
            for xs in product(rows, repeat=r):
                w = predict(xs)
                self.assertEqual(w.stopped, [BEGIN+10+common(xs)]*r)

    def test_barrier(self):
        for k in (1, 7, 33, 257):
            for m in (0, 7, 259):
                h = arrival(m, k)
                raw = bytes([2])*(h+92)+bytes([3])
                for own in (0, h//3, h):
                    self.assertEqual(origin(raw, own), h)
                for n in range(k+1):
                    self.assertEqual(unpack(h+BEGIN+5*k+n, k), (m, n))

    def test_training(self):
        rows = ["1"+"".join(v) for v in product("01", repeat=2)]
        for choice in product(rows, repeat=3):
            for a, b in product(range(3), repeat=2):
                w = predict(choice, Paths(phases=(a, 0, b)))
                self.assertEqual(len(set(w.stopped)), 1)
        w = Paths(phases=(0, 1))
        self.assertEqual(ticks(("1111", "0111"), w).stopped, [361, 361])
        with self.assertRaises(RuntimeError):
            predict(("1111", "0111"), w)

    def test_delays(self):
        for low in range(2, 6):
            for a, b in product(range(low-1), repeat=2):
                w = Paths(low, delays=((0, a), (b, 0)))
                for word in ("0000", "1111", "0011"):
                    x = predict((word, "1010"), w)
                    self.assertEqual(x.stopped, [BEGIN+(low+3)*4+2*word[::2].count("1")]*2)
        with self.assertRaises(RuntimeError):
            decode(338+6*4, 4, 3)

    def test_fixed(self):
        cases = list(fixed_search())
        self.assertEqual(len(cases), 13)
        self.assertEqual(max(cases), (288, tuple(fixed(288))))
        for n in range(1, 289):
            total, free = 0, 245
            for t, size in fixed(n):
                self.assertGreaterEqual(t, free)
                j = total+size-96
                if j >= 0:
                    self.assertLess(BEGIN+6*j, t+90)
                self.assertLessEqual(t+92, BEGIN+5*total)
                total += min(n-total, size)
                free = t+248
            self.assertEqual(total, n)
        with self.assertRaises(RuntimeError):
            fixed(289)

    def test_edge_counter(self):
        for n in (1, 25, 26, 32, 65, 129, 257, 1024, 1345, 65535):
            a = ("0"*n, "1"*n)
            b = ("1"*n,)*2
            c = ("01"*(n//2)+"0"*(n%2), "1"*n)
            for rows in (a, b, c):
                x = predict(rows)
                self.assertEqual(x.raw[0], x.raw[1])
                tx = follow(n, x.raw[0])
                self.assertEqual(len(tx), (n+63)//64)
                self.assertEqual(tx[0], (245, 64))
                boundary = [BEGIN]
                for col in zip(*rows, strict=True):
                    boundary.append(boundary[-1]+5+int("0" not in col))
                for j, ((p, _), (t, _)) in enumerate(zip(tx, tx[1:]), 1):
                    self.assertGreaterEqual(t-p, 248)
                    self.assertEqual(t, max(493, 1+boundary[64*j-42]))
                    self.assertLess(boundary[64*j-32], t+90)
                    self.assertLessEqual(t+92, boundary[64*j])
                    self.assertLessEqual(t+248, release(n))
                self.assertLessEqual(x.stopped[0], deadline(n, 1))
                self.assertLessEqual(tx[-1][0]+248, release(n))

    def test_census(self):
        self.assertEqual(common(census()), 731)
        self.assertEqual(BOOT+deadline(2048, 1)+245, 13607)
        self.assertLess(13607, (128**2048).bit_length())
