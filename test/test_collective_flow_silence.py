from itertools import product
from random import Random
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import Holds
from collective.flow_choice import banks
from collective.flow_cut import infer
from collective.flow_register import mask
from collective.flow_repair import Queue
from collective.flow_silence import Calendar, Date, addresses, invite, load, meeting, patch, recover, screen
from collective.flow_stage import Register, Stage, direct, equip, repair


def calendars(n, d):
    vs = range(1 << n)
    days = tuple(Date(*v) for v in product((False, True), vs, vs))
    for ds, f in product(product(days, repeat=d), vs):
        yield Calendar(n, ds, f)


def check(c, x, *, raw=False):
    k, y = c.pick(x)
    s, d = c.scan(), len(c.dates)
    r = s.report(x)
    actual = [j for j, v in enumerate(r.votes) if v & 1]
    cost = 1+int(d > 0 and not c.dates[0].enabled)
    if (actual != [k+1] or r.count != int(k == d) or s.finish.decode(r.finish) != y
            or (r.offers[-1], r.holds[-1]) != (cost, d+1)):
        raise RuntimeError(f"Wrong echo for {c} on {x} at {k}")
    if raw:
        a, b = load(c.n, x), recover(c.n)
        full = a + s + b
        p = full.program
        z = a.report().followed_by(r).followed_by(b.program.report(r.finish))
        t = p.split("10")
        if p.check(t, simulate(t), "10") != z or full.result() != y:
            raise RuntimeError("Bad seam")


def address_sweep():
    q = banks(8, 4, 8)
    codes = addresses(9, 8, 32)
    u = mask(256)
    plan = q.program()
    rows = tuple(mask(i//32*32) | (mask(i) ^ mask(i//8*8)) for i in range(256))
    if infer(plan, rows) != rows:
        raise RuntimeError("Graph mismatch")
    choices = {}
    for key in range(512):
        fields = invite(9, codes, key)
        invited = sum(1 << j for j, c in enumerate(codes) if (key & c) == c)
        expected = q.select(invited)
        s = screen(256, fields)
        if s.result(u) != invited or (s+equip(direct(plan))).result(u) != expected:
            raise RuntimeError(f"Lost an election at {key}")
        choices[key] = expected
    if not all(choices[c] == 1 << j for j, c in enumerate(codes)):
        raise RuntimeError("Incomplete addressing")
    return choices


class Calendars(unittest.TestCase):
    def test_empty_and_small(self):
        for n in (0, 1, 2):
            for d in range(3):
                for k, c in enumerate(calendars(n, d)):
                    for x in range(1 << n):
                        check(c, x, raw=k % 101 == 0)

    def test_restart(self):
        for n in (1, 2, 3):
            for k, p, x in product(range(1 << n), repeat=3):
                self.assertEqual(patch(n, k, p).result(x), x & k | p)
        rng = Random(94)
        for _ in range(32):
            rule = banks(2, 3, 2)
            n = rule.n
            x = rng.getrandbits(n)
            a, b = (Calendar(n, tuple(Date(bool(rng.getrandbits(1)), rng.getrandbits(n),
                                         rng.getrandbits(n)) for _ in range(rng.randrange(11))))
                    for _ in range(2))
            p = meeting(rule, x, (), a)
            with self.assertRaisesRegex(RuntimeError, "Incompatible"):
                _ = p+b.scan()
            first = a.pick(rule.select(x))[1]
            s = p.unmetered() + recover(n) + b.scan()
            self.assertEqual(s.result(), b.pick(first)[1])
            t = s.program.split("10")
            self.assertEqual(s.program.check(t, simulate(t), "10"), s.report())

    def test_veto_after_success(self):
        c = Calendar(2, (Date(True, 0, 1), Date(True, 3, 0), Date(True, 2, 0)))
        check(c, 3, raw=True)
        # The veto on date 1 and the response to date 0 happen together.
        # Job 1 is unavailable to veto date 2.
        self.assertEqual(c.scan().report(3).votes, (0, 3, 0, 0, 0))
        q = Queue(4, (1, 0), (0, 0))
        z = repair(q) + c.scan()
        self.assertEqual(z.result(), c.pick(q.reference()[1])[1])
        self.assertEqual(z.program.questions, 1)

    def test_all_addresses(self):
        outcomes = address_sweep()
        self.assertEqual(len(set(outcomes.values())), 272)
        self.assertEqual(outcomes[511], 0x01010101)

    def test_shape(self):
        for n in range(1, 4):
            u = mask(n)

            def instance(code):
                def sites(j):
                    return sum(1 << i for i, k in enumerate(code) if k == j)
                return Register(sites(1), Holds(sites(2), sites(3)))

            regs = {instance(k) for k in product(range(4), repeat=n)}
            family = {r: {r.encode(x) for x in range(u+1) if not x & ~r.bits} for r in regs}
            for a, b in product(regs, repeat=2):
                self.assertEqual(a.contains(b), family[b] <= family[a])
        with self.assertRaises(RuntimeError):
            Stage(Register(4), load(1, 1).program, Register())
        with self.assertRaises(RuntimeError):
            Register(3, Holds(1))
        with self.assertRaises(RuntimeError):
            Register(1).decode(Holds(late=1))
        with self.assertRaises(RuntimeError):
            Calendar(2, (Date(True, 4, 0),))
        with self.assertRaises(RuntimeError):
            screen(1, [(0, 1)])
        with self.assertRaises(RuntimeError):
            invite(2, (3, 4), 0)
        with self.assertRaises(ValueError):
            addresses(8, 8, 32)
