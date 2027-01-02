from dataclasses import replace
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.admissions import Jobs
from collective.flow import A, B, Program, Slot, Vote
from collective.flow_cover import Pair, bidder, publish, retired
from collective.flow_cover_sweep import compare, providers
from collective.flow_return import Directory, Handoff, Window, lookup, query, virtual
from collective.flow_return_install import Delays, install
from collective.flow_return_raw import run, verify
from collective.flow_share import lanes, late, place


def first(m, n):
    return next((i for i in range(n) if m >> i & 1), n)


def checks(test, link, reader, delays=()):
    f = install(link, *reader, delays=delays)
    traces, wire = run(f)
    test.assertEqual(verify(f, traces, wire), link.choices())
    p, policy = reader
    test.assertEqual(traces[-1].answer, int(policy[virtual(p, link.choices()[-1]).report().count]))
    cost = f.budget()
    test.assertEqual(cost["devices"], 3*sum(cost["sites"])+3*len(f.blocks)+3)
    test.assertEqual(cost["nets"], sum(cost["sites"])+3*len(f.blocks)+2)
    return f, wire


class Passage(unittest.TestCase):
    def test_every_pair(self):
        people = tuple(providers(2))
        family = tuple(map(bidder, people))
        plan = place(family, tuple(map(late, family)), fine=True)
        for i, a in enumerate(people):
            for j, b in enumerate(people):
                compare(Pair(a, b), clocks=True, plan=plan.select(i, j))

    def test_chain(self):
        conflicts = (0, 1, 0)
        d = Directory(2, (3, 2, 1, 0))
        for a, b in product(range(8), repeat=2):
            pair = Pair(Jobs(conflicts, a), Jobs((0, 0, 2), b))
            left, right = pair.reference()
            miss = first(7 ^ (left | right), 3)
            grant = first(d.eligible[miss], d.crews)
            for keep in (True, False):
                src, skip = pair.gap(keep=keep)
                pos = Handoff(src, 4, skip=skip)
                out = d.choose(pos)
                self.assertEqual(out.choices(), (miss, grant))
                for target in range(3):
                    p, policy = query(3, 1 << target)
                    self.assertEqual(int(policy[virtual(p, grant).report().count]), target == grant)
        for bits in product(range(4), repeat=3):
            p = lookup(2, bits)
            for i, want in enumerate(bits):
                v = virtual(p, i)
                h = v.report().finish
                self.assertEqual(h.ready(v.group) & 3, want)

    def test_wires(self):
        for a in (0, 1, 3, 7):
            pair = Pair(Jobs((0, 0, 0), a), Jobs((0, 0, 0), 0))
            for keep in (True, False):
                src, skip = pair.gap(keep=keep)
                job = Handoff(src, 4, skip)
                choice = Directory(2, (3, 2, 1, 0)).choose(job)
                reader = query(3, 2)
                for x, y in ((0, 0), (0, 1), (1, 0)):
                    delays = tuple(Delays((8,)*len(p.source.bindings), x, y)
                                   for p in choice.pipeline())
                    f, wire = checks(self, choice, reader, delays)
                    for b, j, t in zip(f.blocks[1:], choice.choices(), wire, strict=True):
                        self.assertEqual(t.match-b.origin, 12*j+x)
                wide = replace(job, window=Window(11, 17))
                stages = (Delays((6,)*len(src.bindings)),)
                checks(self, wide, query(4, 1), stages)

    def test_wrong(self):
        pair = Pair(Jobs((0,), 1), Jobs((0,), 0))
        src, skip = pair.gap()
        port = Handoff(src, 2, skip)
        self.assertEqual(port.choices(), (1,))
        for bad in (Delays((9, 0)), Delays((), 0, 2)):
            f = install(port, *query(2, 2), (bad,))
            r, w = run(f)
            self.assertEqual(r[-1].answer, 0)
            self.assertFalse(bad.valid(port))
            with self.assertRaises(RuntimeError):
                verify(f, r, w)

    def test_malformed(self):
        p = Program(2, (Slot(), Slot(a=Vote(1, 1))))
        with self.assertRaisesRegex(RuntimeError, "Unused"):
            retired(p)
        # The spare site really emits at date 2. A false proof of
        # sufficiency without coverage would require this to succeed.
        no_end = Handoff(publish(p, 0), 2, skip=1)
        with self.assertRaisesRegex(RuntimeError, "No selected"):
            no_end.choices()
        with self.assertRaisesRegex(RuntimeError, "Repeated"):
            retired(p + Program(2, (p.slots[-1],)))
        with self.assertRaisesRegex(RuntimeError, "expiry"):
            lanes(Program(2, (Slot(expire=A),)),
                  Program(2, (Slot(),)))
        with self.assertRaisesRegex(RuntimeError, "markers"):
            no_end.check(Program(2, (Slot(), Slot(expire=B))))
        with self.assertRaisesRegex(RuntimeError, "receiving|Insufficient"):
            no_end.check(Program(2, (Slot(),)))
        with self.assertRaisesRegex(RuntimeError, "delays"):
            Delays((1,)).expand(no_end)
        with self.assertRaisesRegex(RuntimeError, "Unknown"):
            Program(1, (Slot(Vote(2)),))

    def test_self_turn_needed(self):
        p = Program(1, (Slot(), Slot(Vote(1)), Slot(Vote(1))))
        q = Program(1, (Slot(), Slot(Vote(1, 1)), Slot(Vote(1, 1))))
        self.assertEqual(p.report().votes, (0, A, A))
        self.assertEqual(q.report().votes, (0, A, 0))

    def test_timing(self):
        for c in range(4):
            for d in range(13):
                for hit in (True, False):
                    possible = any(Window(u, w).permits(hit, d, c, 0)
                                   for u, w in product(range(12), range(12, 18)))
                    self.assertEqual(possible, c <= 1 and d+c <= 9)
        self.assertTrue(Window(11, 17).permits(False, 6, 0, 0))
        self.assertFalse(Window(11, 17).permits(True, 6, 0, 0))
