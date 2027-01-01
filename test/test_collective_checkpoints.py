import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.checkpoints import Panel, Poll, diagnose, rules
from collective.duplex_raw import simulate
from collective.standings import (Balance, Contest, Provider, Query, Result, listener_result,
                                  receipt)


def costs(c):
    t = c.tape()
    trace = simulate(t)
    return c.check(t, trace)


class Checkpoints(unittest.TestCase):
    def test_deadlines(self):
        q = Query(7, 7, 2)
        self.assertEqual(receipt(q, 3, 4), Result(True, 1, 1))
        self.assertEqual(receipt(q, 3, 2), Result(False, 2, 1))
        self.assertEqual(receipt(q, 3, 1), Result(False, 2, 1))
        self.assertEqual(receipt(q, 3, 0), Result(False, 2, 1))
        self.assertEqual(receipt(Query(1, 3, 0), 3, 0), Result(True, 2, 4))
        self.assertEqual(listener_result([q, q, q], 3, (4, 2, 1)), Result(False, 3, 2))
        a, b = Result(False, 1, 2), Result(True, 2, 0)
        self.assertNotEqual(a.link(b), b.link(a))
        for p, r, s in product((a, b, Result(True, 0, 0)), repeat=3):
            self.assertEqual(p.link(r.link(s)), p.link(r).link(s))

    def test_corner(self):
        # One suffix bit distinguishes the two providers even on a tie.
        # A literal fee at (1,3) violates the modular identity on this square.
        outcomes = []
        for x, y in ((1, 3), (2, 2), (1, 2), (2, 3)):
            ps = (Provider((1 << (4-x))+1), Provider(1 << (4-y)))
            read = rules(4, (4, 6), "01")
            other = rules(4, (4, 1), "00")
            c = Contest(4, 2, ps, (read, other))
            report = costs(Panel(c, (Poll(2),)))
            outcomes.append(report["fees"][0].paid)
            self.assertEqual(report["successes"], int((x, y) == (1, 3)))
        self.assertEqual(outcomes, [1, 0, 0, 0])

    def test_collision(self):
        local = []
        for active, rank in (({0, 1}, 2), ({0, 2, 3, 7}, 1)):
            ps = tuple(Provider(x, x in active, prefix=2) for x in (0, 1, 2, 3, 7))
            c = Contest(3, 3, ps, ((Query(0, 0),)*3,))
            p = Panel(c, (Poll(1),))
            t = p.tape()
            r = simulate(t)
            self.assertEqual(p.check(t, r)["ranks"][0], rank)
            self.assertEqual(Balance.read(t, r.dates[0]), Balance(6, 5+rank))
            for mask in (1, 3):
                fast = Panel(c, (Poll(1, select=mask),), backup=True)
                tape = fast.tape()
                trace = simulate(tape)
                report = fast.check(tape, trace)
                self.assertEqual(tape.active+1, t.active)
                self.assertEqual(report["ranks"][0], rank)
                self.assertEqual(report["offers"], (3 if rank == 1 else 1,))
                self.assertEqual(trace.answer, int(rank == 1 or mask == 1))
            base = c.tape()
            bad = replace(t, actions=base.actions+t.actions[-1:],
                          select=t.select[1:], table=t.table[1:])
            w = simulate(bad)
            w.check(bad)
            local.append((w.dates[0], w.answer))
        self.assertEqual(local, [((216, 338), 1)]*2)

    def test_diagnosis(self):
        for standby in (False, True):
            for backup in (False, True):
                roster = (Provider(9), Provider(4), Provider(4, True), Provider(3, standby))
                queries = tuple(diagnose(4, tests) for tests in ((4, 2), (1, 1), (4, 4)))
                t = Panel(Contest(4, 2, roster, queries), (Poll(7, select=3),), backup=backup)
                tape = t.tape()
                r = simulate(tape)
                report = t.check(tape, r)
                self.assertEqual(report["eligible"], 1)
                self.assertEqual(tape.active, 12 if backup else 13)
                self.assertEqual(r.answer, int(standby and backup))
                self.assertEqual([Balance.read(tape, dates).relay-1 for dates in r.dates[4:-1]],
                                 [3, 1, 2])
                self.assertEqual(report["ranks"], (1, 2, 2, 3 if standby else 0))

    def test_simultaneous(self):
        qs = tuple(rules(4, (7, 7), "01") for _ in range(3))
        p = Panel(Contest(4, 2, (Provider(10), Provider(3)), qs),
                  (Poll(0), Poll(1), Poll(1, 2, 3), Poll(4, 1, 2), Poll(0, 0, 0)))
        report = costs(p)
        self.assertEqual(report["offers"], (0, 1, 3, 3, 0))
        self.assertEqual(report["successes"], 4)
        self.assertEqual(report["eligible"], 7)
        blank = replace(p, contest=replace(p.contest, providers=()))
        self.assertEqual(costs(blank)["successes"], 1)
        self.assertEqual(costs(replace(p, polls=()))["successes"], 0)

    def test_reject(self):
        c = Contest(1, 0, (Provider(1),), ((),))
        for bad in (lambda: rules(1, (1,), "1"), lambda: rules(3, (0,), ""),
                    lambda: Contest(2, 1, (), ((Query(0, 0, 4),),)),
                    lambda: Poll(1, 1), lambda: Poll(-1), lambda: Poll(0, 1, 4),
                    lambda: Panel(c, (Poll(2),)), lambda: Panel(c, (), "10"),
                    lambda: Panel(c, (Poll(0, 1, 3),), backup=True),
                    lambda: Panel(c, (), backup=1), lambda: diagnose(0, []),
                    lambda: Panel(replace(c, policy="1"), ())):
            with self.assertRaises(RuntimeError):
                bad()
