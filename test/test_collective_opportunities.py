import sys
import unittest
from dataclasses import replace
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.dispatch import Gate, desk, vehicle, width
from collective.duplex_raw import simulate
from collective.opportunities import IDLE, Bid, Need, Program, Round
from collective.opportunity_cases import cascade, demo, mixed, small, tie
from collective.opportunity_trials import edited, faults, queues, roles, slot_check
from collective.summons import Alphabet, best, price, shortest


class Opportunities(unittest.TestCase):
    def test_local_jobs(self):
        self.assertEqual(roles(1)["runs"], 324)
        for sample in (mixed(), tie()):
            t = sample.tape()
            oracle = slot_check(sample)
            self.assertEqual(sample.check(t, simulate(t)), oracle)

    def test_reject(self):
        for constructor, args in (
                (Round, (1, (Bid(1),))), (Round, (0, (Bid(0),))),
                (Round, (2, (Need(2),))), (Round, (0, (Need(0),))),
                (Round, (0, (IDLE,), True)), (Round, (2, (Bid(-1),))),
                (Program, ((False,), (), "0")), (Program, ((True,), (Round(1, (Bid(0),)),), "1")),
                (Program, ((True,), (Round(1, (IDLE, IDLE)),), "1")),
                (Program, ((True,), (), "01")), (Gate, (1, 1, (2,))),
                (Gate, (1, 2, (1,))), (Gate, (1, 1, (True,)))):
            with self.subTest(constructor=constructor, args=args), self.assertRaises(RuntimeError):
                constructor(*args)
        for changes in (dict(score_bits=0), dict(prices=(0, 7, None, 9)),
                        dict(scores=((0, 0, 0, 8),)*4), dict(policy="101"),
                        dict(gates=(Gate(1, 0, (None,)),)), dict(enabled=(0,)*4)):
            with self.subTest(changes=changes), self.assertRaises(RuntimeError):
                replace(demo(), **changes)

    def test_awards(self):
        self.assertEqual(queues(1)["runs"], 512)
        for name, c in small():
            t = c.program().tape()
            with self.subTest(name=name):
                result = c.check(t, simulate(t))
                self.assertEqual(result["decision"], c.direct()["decision"])
        self.assertEqual(demo().direct()["hired"], (1, None, None, 2))
        self.assertEqual(demo().direct()["exit"], (6, 6, 2, 5, 1, 1, 6, 3, 4, 6))

    def test_negative(self):
        r = faults()
        self.assertEqual(r["missing-silence"]["changed"], [1])
        self.assertEqual(r["late-entry"]["answers"], (1, 0))
        self.assertEqual(r["wrong-contact"]["answers"], (1, 0))

    def test_order(self):
        for n, s, marked in product(range(1, 18), range(1, 5), (False, True)):
            d = width(n, s, marked)
            q = 1 << s
            codes = [code for x in range(q) for code in
                     (desk(n, s, x, marked), *(vehicle(n, x, i, marked) for i in range(n)))]
            codes.append(desk(n, s, q, marked))
            self.assertEqual(codes, sorted(set(codes)))
            booked = desk(n, s, None, marked)
            self.assertLess(codes[-2], booked)
            self.assertLess(max(booked, codes[-1]), (1 << d)-1)
            if marked:
                self.assertTrue(booked & 1)
                self.assertEqual([c & 1 for c in codes], ([0]+[1]*n)*q+[0])
                self.assertLessEqual(1 << (d-2), n*q)
            else:
                self.assertLess(1 << (d-1), q*(n+1)+2)

    def test_layers(self):
        self.assertEqual(best(25).capacity, 405)
        self.assertEqual(shortest(400, False).slots, 26)
        for sizes, rank in (((1, 2, 2), 1), ((3, 4), 2), ((2, 2, 2), 2), ((), 0)):
            a = Alphabet(sizes, rank)
            names = a.names(a.capacity)
            self.assertEqual(len(set(names)), a.capacity)
            for i, name in enumerate(names):
                gates = a.invite(names, a.publication(name))
                reach = [j for j in range(len(names)) if all(
                    g.tests[j] is None or g.tests[j] & g.signal for g in gates)]
                self.assertEqual(reach, [i])

    def test_cascade(self):
        x, y = (cascade(bool(i)) for i in range(2))
        a, b = (d.program() for d in (x, y))
        self.assertEqual(edited(a.tape(), b.tape()), [(1, 15)])
        self.assertEqual(x.compare(slot_check(a))["hired"], (*range(1, 8), None))
        self.assertEqual(y.compare(slot_check(b))["hired"], tuple(range(8)))
        p = price(400, 8, 16, shortest(400))
        self.assertEqual((p["active"], p["ports"]), (a.slots, len(a.enabled)))
        self.assertEqual((p["margin"], p["wall"]), (542, 8443))


if __name__ == "__main__":
    unittest.main()
