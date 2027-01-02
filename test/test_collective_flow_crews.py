"""Separate roster allocator, exhaustive small layouts and missed renewals."""

import sys
import unittest
from collections import deque
from dataclasses import replace
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import A, B, Holds, Program, Slot, Vote
from collective.flow_crews import Bid, Job, booking, tickets
from collective.flow_screen import Block, guarded, require_all


def allocate(n, enabled, jobs, unique):
    live = {i for i in range(n) if enabled >> i & 1}
    dates = [len(jobs)+1 if i in live else 0 for i in range(n)]
    awards = []
    for j, job in enumerate(jobs, 1):
        hired = set()
        for k in range(len(job.widths)):
            bidders = [i for i in live if job.bids[i] is not None and job.bids[i].role == k]
            if not bidders:
                hired.clear()
                break
            best = max(job.bids[i].key for i in bidders)
            tied = [i for i in bidders if job.bids[i].key == best]
            hired.update([max(tied)] if unique else tied)
        for i in hired:
            dates[i] = j
        live -= hired
        awards.append(bool(hired))
    return tuple(dates), tuple(awards), sum(1 << i for i in live)


def shortest(n):
    # No schedules or vote library involved. Each state lists *available*
    # people on every possible initial roster. Keep the early holds fixed.
    all_inputs = tuple(range(1 << n))
    target = (0,)*(len(all_inputs)-1)+(all_inputs[-1],)
    queue = deque([(all_inputs, 0)])
    seen = {all_inputs}
    while queue:
        state, cost = queue.popleft()
        if state == target:
            return cost
        for s, t, renew in product(all_inputs, all_inputs, (False, True)):
            step = tuple(a & ~t if s & a else a if renew else x
                         for x, a in enumerate(state))
            if step not in seen:
                seen.add(step)
                queue.append((step, cost+1))
    raise AssertionError("Unreachable")


def changed(p, j, **edits):
    return Program(p.sites, p.slots[:j]+(replace(p.slots[j], **edits),)+p.slots[j+1:])


class Crews(unittest.TestCase):
    def test_shortest(self):
        self.assertEqual([shortest(k) for k in (2, 3)], [4, 5])

    def test_route(self):
        n = 3
        # The first and last clauses may overlap. The middle and last may not.
        for a, b, c in product(range(8), repeat=3):
            plans = [(Block((a, b, c)),)]
            if not (b & c):
                plans.append((Block((a, b, c), pivot=True),))
            plans.append((Block((a, b), pivot=True), Block((c,))))
            for blocks in plans:
                for target in (2, 7):
                    p = require_all(n, blocks, target)
                    for x in range(8):
                        hold = 0 if a & x and b & x and c & x else x & target
                        self.assertEqual(p.report(Holds(7 ^ x)).finish, Holds(7 ^ x, hold))

    def check_jobs(self, n, x, jobs, *, unique=False, raw=False):
        bills, awards, final = allocate(n, x, jobs, unique)
        roles = [j.by_id() for j in jobs] if unique else jobs
        p = booking(n, x, roles)
        length = 1+sum(j.slots for j in roles)
        self.assertEqual(len(p.slots), length)
        self.assertEqual(p.questions, len(jobs))
        if raw:
            policy = "".join(str(i % 2) for i in range(len(jobs)+1))
            tape = p.split(policy)
            trace = simulate(tape)
            r = p.check(tape, trace, policy)
            self.assertEqual(tickets(tape, trace.dates), bills)
            self.assertEqual(trace.answer, sum(awards) % 2)
        else:
            r = p.report()
        self.assertEqual(r.count, sum(awards))
        results = tuple(bool(v & A) for s, v in zip(p.slots, r.votes, strict=True) if s.sample)
        self.assertEqual(results, awards)
        self.assertEqual(r.finish, Holds(((1 << n)-1) ^ final))
        self.assertEqual(bills, tuple(length+1-a-b for a, b in zip(r.offers, r.holds, strict=True)))

    def test_small(self):
        for bids in product([None]+[Bid(i, b) for i in (0, 1) for b in (0, 1)], repeat=3):
            j = Job((1, 1), bids)
            for x in range(8):
                self.check_jobs(3, x, [j])
                self.check_jobs(3, x, [j], unique=True)
        jobs = [Job((0, 0), row) for row in product((None, Bid(0, 0), Bid(1, 0)), repeat=3)]
        for a, b, x in product(jobs, jobs, range(8)):
            self.check_jobs(3, x, [a, b])

    def test_rollback(self):
        m, p, d = (Bid(i, 0) for i in range(3))
        last = Job((0, 0), (m, p, None))
        for first in (Job((0, 0, 0), (m, p, None)), Job((0, 0, 0), (m, p, d))):
            self.check_jobs(3, 7, [first, last], raw=True)
        self.assertEqual(allocate(3, 3, [first, last], False)[:2], ((2, 2, 0), (False, True)))
        self.check_jobs(3, 5, [], raw=True)

    def test_turns(self):
        rng = Random(129768)
        for _ in range(48):
            roster = []
            n = rng.randrange(4, 13)
            for _ in range(rng.randrange(1, 7)):
                widths = tuple(rng.randrange(5) for _ in range(rng.randrange(2, 6)))
                roles = [rng.randrange(len(widths)+1) for _ in range(n)]
                bids = tuple(None if r == len(widths) else Bid(r, rng.randrange(1 << widths[r]))
                             for r in roles)
                roster.append(Job(widths, bids))
            self.check_jobs(n, rng.randrange(1 << n), roster, unique=bool(rng.getrandbits(1)), raw=True)

    def test_silent_damage(self):
        j = Job((0, 0, 0), tuple(Bid(i, 0) for i in range(3)))
        p = booking(3, 7, (j,))
        b = changed(p, 3, a=Vote(3))
        first, wrong = p.split("01"), b.split("01")
        t = simulate(first)
        u = simulate(wrong)
        self.assertEqual(t.bus, u.bus)
        self.assertEqual((t.answer, t.sample), (u.answer, u.sample))
        self.assertEqual(tickets(first, t.dates), (1, 1, 1))
        self.assertEqual(tickets(wrong, u.dates), (0, 1, 1))

    def test_expiry_damage(self):
        j = Job((0, 0), (Bid(0, 0), Bid(1, 0)))
        p = booking(2, 2, (j,))
        b = changed(p, 3, expire=0)
        self.assertEqual((p.report().count, b.report().count), (0, 1))
        self.assertEqual((simulate(p.split("01")).answer, simulate(b.split("01")).answer), (0, 1))

    def test_reject(self):
        body = Program(2, (Slot(expire=B),))
        for f in (lambda: Job((1,), (None,)), lambda: Job((1, 0), (Bid(1, 1),)),
                  lambda: booking(1, 3, ()), lambda: Block((1,), pivot=True),
                  lambda: Block((1, 2, 2), pivot=True), lambda: Block((1, 1), True, True),
                  lambda: require_all(2, [Block((1,)), Block((1, 2), True, True)]),
                  lambda: guarded(body, (Block((2,)),), 1)):
            with self.assertRaises(RuntimeError):
                f()


if __name__ == "__main__":
    unittest.main()
