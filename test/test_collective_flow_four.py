"""Two nested sets, independent of the waveform and hold interpreter."""

import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import flow_core as core, flow_four as four
from collective.duplex_raw import simulate
from collective.flow import Holds, Program, Vote
from collective.flow_four import WAKE, RETIRE, Question, Protect
from collective.flow_inplace import Edit
from collective.flow_screen import Block, isolate, predicate, require_all, shrink


def present(n, x):
    return {i for i in range(n) if x >> i & 1}


def encode(people):
    return sum(1 << i for i in people)


def roster(n, x, waiting, word):
    members = present(n, x)
    late = present(n, waiting)
    for cmd in word:
        ready = members - late
        if cmd is WAKE:
            if not ready:
                members = set(range(n))
        elif cmd is RETIRE:
            members = late.copy()
        else:
            selected = present(n, cmd.speakers)
            if isinstance(cmd, Question):
                late = members.copy() if selected & ready else set()
            elif selected & ready:
                late.update(ready - selected)
        yield Holds(((1 << n)-1) ^ encode(members), encode(late))


class Four(unittest.TestCase):
    def test_model(self):
        letters = [WAKE, RETIRE] + [f(s) for s in range(4) for f in (Question, Protect)]
        for w in product(letters, repeat=3):
            p = four.lower(2, w)
            for x, y in product(range(4), repeat=2):
                if y & ~x:
                    continue
                got = [h for _, _, h in p.events(Holds(3 ^ x, y))]
                self.assertEqual(got, list(roster(2, x, y, w)))

    def test_reset_and_move(self):
        for n in range(1, 5):
            u = (1 << n)-1
            for y in range(u+1):
                fixed = four.lower(n, four.reset(n, y))
                if 0 < y < u:
                    self.assertEqual(len(fixed.slots), 5)
                    # Four slots cannot work on both empty and y.
                    short = four.lower(n, four.reset(n, y)[1:])
                    self.assertEqual(short.report(Holds(u)).finish, Holds(u ^ y))
                    self.assertNotEqual(short.report(Holds(u ^ y)).finish, Holds(u ^ y))
                for x in range(u+1):
                    self.assertEqual(fixed.report(Holds(u ^ x)).finish, Holds(u ^ y))
                if y == u:
                    continue
                for w in (four.lower(n, four.turn(n, y)), Program(n, core.turn(n, y))):
                    for x in range(u+1):
                        z = u if not x else y if x == u else 0 if x == y else x
                        self.assertEqual(w.report(Holds(u ^ x)).finish, Holds(u ^ z))

    def test_edits(self):
        n, u = 3, 7
        for a, b, m in product(range(8), range(8), (False, True)):
            edit = Edit(a, b, m)
            one = four.lower(n, four.code(n, edit))
            two = Program(n, core.code(n, edit))
            self.assertLessEqual(len(one.slots), 18*n+36)
            self.assertLessEqual(len(two.slots), 12*n+48)
            for x in range(u+1):
                y = b if x == a else a if x == b and not m else x
                for p in (one, two):
                    self.assertEqual(p.report(Holds(u ^ x)).finish, Holds(u ^ y))

    def check_tables(self, n, tables, x, i, raw=False):
        want = x
        for f in tables:
            want = f[want]
        for compiler, cost, edge in ((four, 18*n+36, 7), (core, 12*n+48, 2)):
            p = compiler.program(n, x, tables, i)
            self.assertLessEqual(len(p.slots), cost*len(tables)*(1 << n)+edge)
            if raw:
                t = p.split("01")
                r = p.check(t, simulate(t), "01")
            else:
                r = p.report()
            self.assertEqual((r.finish, r.count), (Holds((1 << n)-1 ^ want), want >> i & 1))

    def test_arbitrary(self):
        for f in product(range(4), repeat=4):
            for x in range(4):
                self.check_tables(2, [f], x, x % 2)
        rng = Random(219045)
        for _ in range(16):
            tables = [[rng.randrange(8) for _ in range(8)] for _ in range(3)]
            self.check_tables(3, tables, rng.randrange(8), rng.randrange(3), True)

    def test_fast(self):
        for n in range(2, 6):
            for i, j in product(range(n), repeat=2):
                if i == j:
                    continue
                gate = four.controlled(n, j, i)
                self.assertEqual(len(gate.slots), 8)
                for x in range(1 << n):
                    y = x if x >> j & 1 else x ^ (1 << i)
                    r = gate.report(Holds(((1 << n)-1) ^ x))
                    self.assertEqual(r.finish, Holds(((1 << n)-1) ^ y))
                    self.assertEqual(gate.report(r.finish).finish, r.start)

    def test_bystanders(self):
        for n in (3, 16, 32):
            u = (1 << n)-1
            p = four.controlled(n, 1, 0)
            for x in (0, 1, 2, 3, u, u-1, u-2, u-3):
                word = four.lower(n, four.load(n, x)) + p + four.lower(n, four.read(n, 0))
                tape = word.split("01")
                r = word.check(tape, simulate(tape), "01")
                y = x if x & 2 else x ^ 1
                self.assertEqual((r.count, r.finish), (y & 1, Holds(u ^ y)))
            # Coupling listeners back to speakers can recruit a bystander.
            bad = replace(p.slots[5], b=Vote(2, u ^ 2))
            q = Program(n, p.slots[:5] + (bad,) + p.slots[6:])
            self.assertEqual(q.report(Holds(u)).finish, Holds(2))
            self.assertNotEqual(p.report(Holds(u)).finish, Holds(2))

    def test_reject(self):
        for f in (lambda: four.lower(2, [Question(4)]), lambda: four.turn(2, 3),
                  lambda: four.controlled(2, 0, 0), lambda: four.lower(2, [Protect(-1)]),
                  lambda: core.program(3, 0, [[1]], 0), lambda: four.reset(2, 4)):
            with self.assertRaises(RuntimeError):
                f()


class Screen(unittest.TestCase):
    def test_veto(self):
        u = 7
        for a, p, v in product(range(8), repeat=3):
            if p & v:
                with self.assertRaises(RuntimeError):
                    Block((a, p), pivot=True, veto=v)
                continue
            q = require_all(3, [Block((a, p), pivot=True, veto=v)])
            for x in range(8):
                ok = a & x and p & x and not v & x
                self.assertEqual(q.report(Holds(u ^ x)).finish, Holds(u ^ x, 0 if ok else x))

    def test_exact(self):
        for y in range(16):
            p = isolate(4, y)
            self.assertEqual(len(p.slots), y.bit_count()+2 if y else 1)
            for x in range(16):
                self.assertEqual(p.report(Holds(15 ^ x)).finish, Holds(15 ^ x, 0 if x == y else x))
        with self.assertRaises(RuntimeError):
            shrink(1, (1, 1))
        for f in product(*([y for y in range(8) if not y & ~x] for x in range(8))):
            q = shrink(3, f)
            for x, y in enumerate(f):
                self.assertEqual(q.report(Holds(7 ^ x)).finish, Holds(7 ^ y))

    def test_polarity(self):
        for f in product(range(2), repeat=8):
            for x, y in enumerate(f):
                p, policy = predicate(3, x, f)
                self.assertLessEqual(len(p.slots), 28)
                if sum(f) == 1:
                    tape = p.split(policy)
                    r = p.check(tape, simulate(tape), policy)
                else:
                    r = p.report()
                self.assertEqual((int(policy[r.count]), r.finish), (y, Holds(7 ^ x)))


if __name__ == "__main__":
    unittest.main()
