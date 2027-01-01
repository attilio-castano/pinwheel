from itertools import permutations, product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import Ballot, Holds, Program, Slot, Vote
from collective.flow_binary import Clock
from collective.flow_repair import Queue
from collective.flow_route import handoff, on, unmetered


class Route(unittest.TestCase):
    def test_order(self):
        b = Clock(2)
        for pos in permutations(range(3), 2):
            for x in range(4):
                p = on(b.load(x)+b.gate(0, 2, 6)+b.observe(1), 3, pos)
                y = x ^ (x >> 1)
                z = p.check(p.split("10"), simulate(p.split("10")), "10")
                self.assertEqual(z.finish, Holds(sum(1 << j for k, j in enumerate(pos)
                                                     if not (y >> k & 1))))
                self.assertEqual(z.count, 1-(y & 1))

    def test_table_from_grants(self):
        for mark, flag, edge in product(range(8), range(4), range(2)):
            q = Queue(mark, (0, flag), (0, edge))
            _, grants = q.reference()
            values = (3, 2, 0, 3)
            p = handoff(q.program(), (0, 1), values, 1)
            z = p.report()
            self.assertEqual(p.questions, 1)
            self.assertEqual(z.finish, Holds(3 ^ values[grants]))
            self.assertEqual(z.count, 1 - (values[grants] >> 1))
            if mark == 2:
                p.check(p.split("10"), simulate(p.split("10")), "10")

    def test_public_renewal_is_global(self):
        p = Program(1, (Slot(expire=1),))
        self.assertEqual(on(p, 2, (1,)).report(Holds(1)).finish, Holds())

    def test_scope(self):
        p = Program(2, (Ballot(Vote(1)),))
        self.assertEqual(unmetered(p).questions, 0)
        with self.assertRaises(RuntimeError):
            on(p, 4, (3, 0))
        self.assertEqual(on(p, 4, (3, 0), local_enables=True).report().offers, (1, 0, 0, 1))
        for mapping in ((1,), (2, 2), (4, 0)):
            with self.assertRaises(RuntimeError):
                on(p, 4, mapping, local_enables=True)
