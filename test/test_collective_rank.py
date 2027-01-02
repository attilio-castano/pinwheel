"""Portable tests for ranked replies. Public-pin checks have their own runner."""
from dataclasses import replace
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.ranking import Contest, Group, Timing, check, expected, images, ranking, ticks
from collective.rank_pins import vote


KEYS = ("0000", "1011", "0011", "1111")
IDS = ("1000", "0100", "0010", "0001")
ORDER = Contest("1111", KEYS, IDS, 4)


class Ranking(unittest.TestCase):
    def test_single_bit_breaks_tie(self):
        a, b = vote()
        self.assertEqual((len(a.keys), len(a.query)), (64, 256))
        self.assertEqual(images(a), images(b))
        self.assertEqual(a.keys, b.keys)
        self.assertEqual((int(a.query, 2) ^ int(b.query, 2)).bit_count(), 1)
        self.assertEqual(ranking(a)[0], Group(64, (8, 27), "1"))
        self.assertEqual(ranking(b)[0], Group(65, (27,), "0"))
        self.assertEqual(check(a).samples, [1799])
        self.assertEqual(check(b).samples, [1795])

    def test_programs(self):
        items = images(ORDER)
        self.assertEqual(len(items), 11)
        self.assertEqual(items[0].words, (0x80420c00801, 2))
        self.assertEqual(items[1].words, (0x80400400801, 2))
        self.assertEqual(items[5].words, (0x403c100000000001, 0x70c00000, 0x50400000,
                                         0x50400000, 0x50400000, 2))
        self.assertEqual(items[-2].words, (0x403c000000000001, 2))
        self.assertEqual(items[-2].idle_enabled, 4)
        self.assertEqual(items[-1].words, (0x28000000000004, 0x4008000800000001, 2))
        # Only the sender waveforms change between overlap and distance.
        self.assertEqual([it.words for it in items[5:]],
                         [it.words for it in images(replace(ORDER, distance=True))[5:]])

    def test_order(self):
        r = check(ORDER)
        self.assertEqual(r.data, "0001" "0100" "0010" "1000")
        self.assertEqual([row[-1] for row in r.hits], [83, 37, 58, 16, 104])
        self.assertEqual(r.samples[::4], [23, 44, 65, 90])
        # The extra assertion on entering the last cell is visible.
        self.assertEqual([i for i, e in enumerate(r.counters[3]) if e & 1],
                         [17, *range(20, 37)])

    def test_early_stop_and_ties(self):
        empty = replace(ORDER, query="0000")
        self.assertEqual(check(empty).data, "1111" + "0"*12)
        one = replace(ORDER, take=1, query="1000", payloads=("01", "10", "01", "11"))
        self.assertEqual(check(one).data, "11")
        self.assertEqual(len(expected(one)[1]), 2)
        self.assertEqual(check(replace(one, costs=(0, 0, 0, 1), max_cost=1)).data, "10")

    def test_distance(self):
        c = Contest("01101", ("00000", "11111", "00101", "00111"),
                    ("110", "011", "100", "010"), 4, True)
        self.assertEqual(c.counts, (6, 11, 8, 9, 12))
        self.assertEqual(ranking(c), [Group(-1, (2,), "100"),
                                     Group(-2, (1, 3), "011"),
                                     Group(-3, (0,), "110")])
        self.assertEqual(check(c).data, "100" "011" "110" "000")
        costly = replace(c, costs=(0, 1, 3, 0), max_cost=3)
        self.assertEqual(check(costly).data, "010" "111" "100" "000")

    def test_all_small_panels(self):
        for n in (1, 2):
            words = [format(i, f"0{n}b") for i in range(1 << n)]
            for q, a, b, d in product(words, repeat=4):
                for distance in (False, True):
                    c = Contest(q, (a, b, d), ("100", "010", "001"), 3, distance)
                    for p in range(4, 9):
                        for delay in range(max(p-4, 1)):
                            check(c, Timing(p, delay=delay))

    def test_timing_controls(self):
        for t in (Timing(early=False), Timing(delay=1), Timing(5, delay=1)):
            self.assertEqual(ticks(ORDER, t).data, "0011" "0001" "0100" "0000")
        self.assertEqual(ticks(ORDER, Timing(early=False, hold=False)).data,
                         "0011" "1000" "0000" "0000")
        for delay in range(3):
            check(ORDER, Timing(data_delay=delay))
        self.assertEqual(ticks(ORDER, Timing(data_delay=3)).data, "0000001000010100")

    def test_boundaries(self):
        maximum = Contest("1", ("1",), ("1"*62,), 1)
        self.assertEqual(len(images(maximum)[2].words), 64)
        self.assertEqual(check(maximum).data, "1"*62)
        for scale in (1, 2):
            n = (65535-2)//scale
            self.assertLessEqual(Contest("0"*n, ("1"*n,), ("1",), 1, scale == 2).counts[-1], 65535)
            with self.assertRaises(RuntimeError):
                Contest("0"*(n+1), ("1"*(n+1),), ("1",), 1, scale == 2)
        for change in (dict(take=0), dict(take=5), dict(take=True), dict(query="100!"),
                       dict(costs=(0, 1, 2, 0)), dict(payloads=("1"*17,)*4),
                       dict(payloads=("1"*63,)*4, take=1), dict(keys=KEYS[:-1])):
            with self.assertRaises(RuntimeError):
                replace(ORDER, **change)
