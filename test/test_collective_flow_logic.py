import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import A, BOTH, Holds, Program
from collective.flow_logic import FLIP, Bank, Update, when


def encode(b, x):
    y = ((1 << b.n)-1) ^ x
    return Holds(y | y << b.n if b.paired else y)


def reference(u, x, paired):
    yes = any(((x >> i) & 1) != paired for i in range(u.n) if u.sources >> i & 1)
    y = sum((1 << i) for i, op in enumerate(u.tables)
            if op & (1 << ((x >> i & 1) + (2 if yes else 0))))
    return yes, y


class Logic(unittest.TestCase):
    def test_every_table_pair_votes_and_rewrites(self):
        for paired, f, g, a in product((False, True), range(16), range(16), range(4)):
            u = Update(a, (f, g))
            b = Bank(2, paired, not u.conditional)
            step = b.step(u)
            self.assertEqual(len(step.slots), (9 if u.conditional else 15)-paired)
            for x in range(4):
                c, y = reference(u, x, paired)
                self.assertEqual(y, u.apply(x, paired=paired))
                result = step.report(encode(b, x))
                self.assertEqual(result.finish, encode(b, y))
                self.assertEqual(result.votes[6-paired], BOTH*c)
                if not paired:
                    self.assertEqual(result.votes[0], A*c)

    def test_mixed_program(self):
        rules = (Update(3, (1, 9, 4, 14, 7)), when(19, (2, 1, 0, 3, 1)),
                 Update(13, (15, 5, 0, 8, 2)), when(15, (1,)*5))
        for paired in (False, True):
            b = Bank(5, paired)
            for x in range(32):
                i, y = x % b.n, x
                r = b.begin(x).report()
                for u in rules:
                    _, y = reference(u, y, paired)
                    r = r.followed_by(b.step(u).report(r.finish))
                    self.assertEqual(r.finish, encode(b, y))
                p = b.program(x, rules, i)
                t = p.split("01")
                actual = p.check(t, simulate(t), "01")
                self.assertEqual(r.followed_by(b.read(i).report(r.finish)), actual)
                self.assertEqual((actual.finish, actual.count), (encode(b, y), y >> i & 1))

    def test_two_broadcasts_before_readout(self):
        for paired in (False, True):
            n = 8
            b = Bank(n, paired, double=False)
            self.assertEqual(b.sites, 17 if paired else 11)
            step = b.step(when(1, (FLIP,)*n))
            observed = set()
            for x in range(1 << n):
                r = (b.begin(x)+step).report()
                y = x ^ (255 if bool(x & 1) != paired else 0)
                self.assertEqual(r.finish, encode(b, y))
                observed.add(r.votes)
            self.assertEqual(len(observed), 2)

    def test_both_pulses_needed(self):
        b = Bank(2, double=False)
        load = b.begin(1)
        step = b.step(when(1, (FLIP, FLIP)))
        self.assertEqual((load+step).report().finish, encode(b, 2))
        v = step.slots[6]
        for early in (False, True):
            broken = replace(v, a=replace(v.a, speakers=0)) if early else (
                replace(v, b=replace(v.b, speakers=0)))
            program = load+Program(b.sites, step.slots[:6]+(broken,)+step.slots[7:])
            program += b.read(0)
            t = program.split("01")
            self.assertEqual(program.check(t, simulate(t), "01").finish,
                             encode(b, 3 if early else 0))

    def test_refusals(self):
        b = Bank(1, double=False)
        for f in (lambda: Bank(0), lambda: Bank(1, paired=1), lambda: Update(2, (7,)),
                  lambda: Update(1, (16,)), lambda: Update(0, ()), lambda: when(1, (4,)),
                  lambda: b.step(Update(0, (8,))), lambda: b.begin(2),
                  lambda: b.step(when(2, (1, 1))), lambda: when(0, (0,)).apply(2)):
            with self.assertRaises(RuntimeError):
                f()


if __name__ == "__main__":
    unittest.main()
