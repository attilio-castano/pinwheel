from itertools import permutations, product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import A, B, Ballot, Program, Pulse, Quiet, Slot, Vote
from collective.flow_place import pack, plan
from collective.flow_tap import tap


def minimum(last, first):
    """Try every injective placement. No sorting and no cut assumption."""
    for k in range(len(first)+1):
        for sites in permutations(last+(-1,)*k, len(first)):
            if all(i is not None and i <= j for i, j in zip(sites, first, strict=True)):
                return k
    raise AssertionError


class Place(unittest.TestCase):
    def test_optimum(self):
        for n, k in product(range(4), repeat=2):
            for last in product((None, -1, 0, 1, 2), repeat=n):
                for first in product(range(3), repeat=k):
                    w = plan(last, first)
                    self.assertEqual(w.extra, minimum(last, first))
                    self.assertEqual(w.extra, max(0, *(w.deficit(t) for t in range(3))))
                    self.assertEqual(len(set(w.assignment)), k)
                    self.assertTrue(all(i < n+w.extra and (i >= n or last[i] <= f)
                                        for i, f in zip(w.assignment, first, strict=True)))

    def test_ties_and_holes(self):
        p = Program(3, (Slot(a=Vote(1, 4)), Slot(b=Vote(2))))
        result, w = pack(p, (1, 2), ((0, B), (A, 0), (B, B)))
        self.assertEqual((w.assignment, w.cut, w.extra), ((1, 0, 3), 0, 1))
        self.assertEqual(result.report().votes, (1, 2))
        self.assertEqual(result.report().finish.early, 5)
        self.assertEqual(result.report().finish.late, 10)
        empty, w = pack(Program(1, ()), (), ((), ()))
        self.assertEqual((w.extra, empty.sites), (1, 2))

    def test_fail_closed(self):
        p = Program(2, (Slot(a=Vote(2)),))
        for masks, taps in (((1,), ((A,),)), ((), ()), ((7,), ()),
                            ((2,), ((4,),)), ((2,), ((A, A),))):
            with self.assertRaises(RuntimeError):
                pack(p, masks, taps)
        with self.assertRaises(RuntimeError):
            pack(Program(2, (Ballot(Vote(1)),)), (3,), ())

    def test_all_phases(self):
        rng = Random(91744)
        for trial in range(150):
            masks = tuple(rng.randrange(8) for _ in range(5))

            def pulse(j, m):
                x = rng.randrange(8) & m
                a = Vote(x, rng.randrange(2)) if j != 1 else Quiet()
                return Pulse(a, Vote(m ^ x), sample=rng.randrange(4),
                             expire=0 if j <= 1 else rng.randrange(4))
            p = Program(3, tuple(pulse(j, m) for j, m in enumerate(masks)))
            taps = tuple(tuple(rng.randrange(4) for _ in masks) for _ in range(rng.randrange(5)))
            new, w = pack(p, masks, taps)
            other = tap(p, taps)
            a, b = new.report(), other.report()
            self.assertEqual((a.votes, a.count), (b.votes, b.count))
            self.assertEqual(a.offers, p.report().offers+(0,)*w.extra)
            for j, i in enumerate(w.assignment, p.sites):
                self.assertEqual(a.holds[i], b.holds[j])
                for x, y in ((a.finish.early, b.finish.early), (a.finish.late, b.finish.late)):
                    self.assertEqual(x >> i & 1, y >> j & 1)
            for i in set(range(p.sites)).difference(w.assignment):
                self.assertEqual(a.holds[i], b.holds[i])
            if trial < 24:
                policy = "1"+"0"*new.questions
                c = new.split(policy)
                new.check(c, simulate(c), policy)
