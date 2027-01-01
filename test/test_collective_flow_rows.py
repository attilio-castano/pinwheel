"""Compare transformations to direct evaluation and replay selected raw pin schedules."""

import sys
import unittest
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import A, B, Holds, Pulse, Quiet, Release, Slot, Vote, schedule
from collective.flow_inplace import Edit
from collective.flow_rows import Alphabet, DUO, TRIO, Rows, walk


class Walk(unittest.TestCase):
    def check(self, n, values):
        steps = tuple(walk(n, values))
        self.assertLessEqual(len(steps), 2 << n)
        paid = [0, 0]
        current = list(range(1 << n))
        for e in steps:
            self.assertEqual(e.a, 0)
            current = [e.apply(v) for v in current]
            paid[e.merge] += 1
        self.assertEqual(tuple(current), tuple(values))
        for p, q in ((12, 6), (17, 12)):
            self.assertLessEqual(p*paid[0]+q*paid[1], (p+q) << n)

    def test_paths_and_cycles(self):
        for n in (1, 2):
            for f in product(range(1 << n), repeat=1 << n):
                self.check(n, f)
        rng = Random(898)
        for n in range(3, 9):
            size = 1 << n
            self.check(n, list(range(size)))
            self.check(n, [1]*size)
            self.check(n, [i ^ 1 for i in range(size)])
            for _ in range(4):
                self.check(n, rng.sample(range(size), size))
                self.check(n, [rng.randrange(size) for _ in range(size)])

    def test_low_bit_first(self):
        # The missing destination 2 occurs before 1. Vacancy is renamed back last.
        self.assertEqual(tuple(walk(2, [0]*4))[-1], Edit(0, 2))
        # A permutation with 0 fixed begins with label 2.
        self.assertEqual(tuple(walk(2, [0, 2, 1, 3])), (Edit(0, 2), Edit(0, 1), Edit(0, 2)))


class Language(unittest.TestCase):
    def test_quiet_is_static(self):
        self.assertEqual(Quiet(2).speakers, 0)
        self.assertEqual(Quiet(2).listeners, 2)
        self.assertFalse(Pulse(b=Vote(0, 2), expire=A).ordered)
        op = Slot(a=Vote(3, 1), b=Quiet(2), expire=A)
        self.assertEqual(op.lower().e, 2)
        self.assertEqual(schedule(2, [op, Release(B)]).slots[0].expire, A | B)
        with self.assertRaises(RuntimeError):
            Slot(b=Vote(0, 2), expire=A)

    def test_reads(self):
        for n in (1, 2, 4):
            for kind in Alphabet:
                r = Rows(n, kind)
                for d in range(1 << n):
                    obs = r.observe(d)
                    self.assertEqual(len(obs.slots), 2 if kind is DUO else 3)
                    self.assertEqual(obs.questions, 1)
                    for x in range(1 << n):
                        y = (r.load(x)+obs).report()
                        self.assertEqual(y.finish, Holds(r.u ^ x))
                        self.assertEqual(y.count, int(bool(x & d)))

    def test_all_two_bit_tables(self):
        for f in product(range(4), repeat=4):
            for kind, share in product(Alphabet, (False, True)):
                r = Rows(2, kind)
                p = r.table(f, share=share)
                price = r.rate if share else 51 if kind is TRIO else 36
                self.assertLessEqual(len(p.slots), 4*price)
                self.assertEqual(p.questions, 0)
                for x, expected in enumerate(f):
                    self.assertEqual(p.report(Holds(3 ^ x)).finish, Holds(3 ^ expected))

    def test_every_edit(self):
        for a, b, merge in product(range(8), range(8), (False, True)):
            op = Edit(a, b, merge)
            for kind in Alphabet:
                p = Rows(3, kind).edit(op)
                for x in range(8):
                    self.assertEqual(p.report(Holds(7 ^ x)).finish, Holds(7 ^ op.apply(x)))

    def test_independent_observation(self):
        # A fixed observation is exported before a later block changes every bit.
        f = [4, 7, 0, 2, 1, 5, 5, 2]
        for kind in Alphabet:
            r = Rows(3, kind)
            body = r.table(f) + r.observe(3) + r.table(list(reversed(range(8))))
            for x, expected in enumerate(f):
                p = r.load(x) + body
                tape = p.split("01")
                got = p.check(tape, simulate(tape), "01")
                self.assertEqual(got.finish, Holds(expected))
                self.assertEqual(got.count, int(bool(expected & 3)))
                if kind is DUO:
                    for cmd in tape.actions:
                        self.assertEqual(cmd.a ^ cmd.b, r.u)
                        self.assertFalse(cmd.e & cmd.d)
                        self.assertEqual(cmd.e ^ cmd.d, r.u)
                        self.assertIn(cmd.keep, (A, B))

    def test_byte_budget(self):
        for kind in Alphabet:
            r = Rows(8, kind)
            for values in ([1]*256, [i ^ 1 for i in range(256)]):
                body = r.table(values)
                self.assertLessEqual(len(body.slots), r.rate*256)
                for i in range(8):
                    body += r.observe(1 << i)
                for x in (0, 111, 255):
                    p = r.load(x)+body
                    result = p.report()
                    self.assertEqual(result.finish, Holds(255 ^ values[x]))
                    self.assertEqual(result.count, values[x].bit_count())
                    self.assertLessEqual(len(p.split("010101010").private(0)), 65535)

    def test_malformed(self):
        r = Rows(2)
        for f in (lambda: Rows(0), lambda: Rows(1, 2), lambda: r.table([1]*3),
                  lambda: r.table([4]*4), lambda: r.table([0]*4, share=1),
                  lambda: r.load(-1), lambda: r.observe(4), lambda: r.ballot(1, 3),
                  lambda: r.edit(Edit(4, 1)), lambda: r.late(1), lambda: r.protect(2),
                  lambda: Rows(1, TRIO).ballot()):
            with self.assertRaises(RuntimeError):
                f()
