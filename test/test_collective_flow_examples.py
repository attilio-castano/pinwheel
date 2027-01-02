from dataclasses import replace
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow_examples import cases, delay, twice, large
from collective.flow_example_pins import omit
from collective.flow import Program


def sweep(q):
    p = q.build()
    tape = q.check(p)
    accepted = set()
    for ds in product(range(3), repeat=4):
        y, x, m, t = ds
        r = simulate(tape, y_delay=y, x_delay=x, marker_lag=m, table_lag=t)
        try:
            p.check(tape, r, q.policy, m)
        except RuntimeError as e:
            if str(e) not in ("Public slot wave", "Detector credits", "Wrong policy bit or address"):
                raise
        else:
            accepted.add(ds)
    return accepted


class Examples(unittest.TestCase):
    def test_independent_results(self):
        for q in cases("small"):
            p = q.build()
            self.assertEqual(q.check(p), p.split(q.policy))
        for bit in (0, 1):
            q = large(bit)
            t = q.check(q.build())
            self.assertEqual((t.active, t.teams), (283, 257))
            self.assertEqual(q.decisions()[1], 1-bit)

    def test_damaged_signals(self):
        for q, i in ((delay(1, 64), 4), (twice(1), 14)):
            p = omit(q, i)
            t = p.split(q.policy)
            r = simulate(t)
            p.check(t, r, q.policy)
            self.assertNotEqual(r.answer, q.decisions()[1])
            with self.assertRaises(RuntimeError):
                q.check(p)
        q = delay(0, 0)
        p = q.build()
        t = q.check(p)
        r = simulate(t, y_delay=1)
        self.assertEqual(r.answer, 0)
        self.assertEqual(r.bus, simulate(t).bus)
        with self.assertRaisesRegex(RuntimeError, "Detector credits"):
            p.check(t, r, q.policy)

    def test_seam_checks_more_than_the_reply(self):
        q = twice(0)
        p = q.build()
        # Job 3 replaces job 2 in the election. Only job 0 is retained.
        slots = list(p.slots)
        slots[0] = replace(slots[0], a=replace(slots[0].a, listeners=4))
        damaged = Program(p.sites, tuple(slots))
        self.assertEqual(damaged.report().finish, p.report().finish)
        self.assertEqual(damaged.report().count, p.report().count)
        with self.assertRaisesRegex(RuntimeError, "Calendar boundary"):
            q.check(damaged)

    def test_all_delays(self):
        for a, b in ((delay(0, 0), delay(1, 0)), (twice(0), twice(1))):
            common = sweep(a) & sweep(b)
            self.assertEqual(common, {(0, x, m, t) for x in range(2) for m, t in
                                      product(range(3), repeat=2) if abs(m-t) <= 1})
