"""Check histories independently of the snapshot frequency formula."""
from dataclasses import replace
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.admissions import path
from collective.duplex_raw import simulate
from collective.flow import A, B, BOTH, Holds, Program, Release, Slot, Vote, schedule
from collective.flow_binary import Clock
from collective.flow_register import Layout
from collective.flow_tap import decode, events, fields, listener, record, snapshot, tap


def visible(t, votes):
    # Direct specification for every field. A at j never commits B at j.
    active = sum(not (votes[j] & A) and 1 << j for j in range(t))
    for j in range(t-1):
        if votes[j] & B or all(not votes[i] & A for i in range(j+1, t)):
            active |= 1 << (t+j)
    return active


class Observing(unittest.TestCase):
    def consistent(self, p, extended, raw=False):
        x, y = p.report(), extended.report()
        self.assertEqual((x.votes, x.count), (y.votes, y.count))
        self.assertEqual(x.finish, Holds(y.finish.early & p.group, y.finish.late & p.group))
        self.assertEqual(x.offers+(0,)*(extended.sites-p.sites), y.offers)
        self.assertEqual(x.holds, y.holds[:p.sites])
        self.assertEqual(len(p.slots), len(extended.slots))
        policy = "".join(str(i % 2) for i in range(p.questions+1))
        s = p.split(policy, local_enables=True)
        z = extended.split(policy)
        for line in ("strobe", "marker", "measure", "table"):
            self.assertEqual(getattr(s, line), getattr(z, line))
        for i in range(p.sites):
            self.assertEqual(s.private(i), z.private(i))
        if raw:
            a, b = simulate(s), simulate(z)
            self.assertEqual(p.check(s, a, policy), x)
            self.assertEqual(extended.check(z, b, policy), y)
            # Guard credits drain after the blank. A site with no offers
            # has the longest drain. It can extend the OR of the relays.
            self.assertEqual(a.bus[:s.period], b.bus[:z.period])
            self.assertEqual((a.hits, a.sample, a.answer), (b.hits, b.sample, b.answer))
            for field in ("relay", "detector", "private", "votes", "mute", "dates"):
                self.assertEqual(getattr(a, field), getattr(b, field)[:p.sites])
            if extended.sites > p.sites:
                old_end = s.period+4*(s.active-min(x.offers))+4
                new_end = z.period+4*z.active+4
                changes = tuple(j for j, (u, v) in enumerate(zip(a.bus, b.bus, strict=True))
                                if u != v)
                expect = tuple(j+d for j in range(old_end, new_end, 4) for d in (1, 4))
                self.assertEqual(changes, expect)
                self.assertTrue(all(b.bus[i] == 1 for i in changes))
        return y.finish

    def test_drain_counterexample(self):
        p = events((1, 0), (1,))
        a = simulate(p.split("1"))
        b = simulate(record(p).split("1"))
        self.assertEqual([i for i in range(len(a.bus)) if a.bus[i] != b.bus[i]], [45, 48])
        self.assertEqual(a.hits, b.hits)
        self.assertEqual(a.dates, b.dates[:2])

    def test_all_events(self):
        for t in range(1, 6):
            found = {}
            for v in product(range(4), repeat=t):
                p = events([j & A for j in v], [j >> 1 for j in v[:-1]])
                c = record(p)
                z = self.consistent(p, c, t <= 3)
                self.assertFalse(z.late)
                ready = z.ready(c.group) >> p.sites
                self.assertEqual(ready, visible(t, v))
                self.assertEqual(snapshot(v), decode(t, ready))
                self.assertEqual(found.setdefault(snapshot(v), ready), ready)
            m = (4**t+2)//3
            self.assertEqual((len(found), len(set(found.values()))), (m, m))
            for r in set(range(1 << (2*t-1)))-set(found.values()):
                with self.assertRaises(RuntimeError):
                    decode(t, r)
        self.assertEqual(decode(0, 0), None)
        self.assertEqual(fields(0), ())

    def test_duplicates_and_private_input(self):
        for marks, flags in product(((0, 1, 1, 0), (1, 0, 0, 1)), ((0, 1, 0), (1, 0, 1))):
            p = events(marks, flags)
            selected = ((B, 2), (A, 3), (B, 2), (B, 0))
            c = record(p, selected)
            r = self.consistent(p, c, True).ready(c.group) >> 2
            w = visible(4, p.report().votes)
            self.assertEqual(r, sum(((w >> fields(4).index(f)) & 1) << i
                                    for i, f in enumerate(selected)))
        p = events((0, 1), (1,))
        for last in (replace(p.slots[-1], expire=0), replace(p.slots[-1], b=Vote(0))):
            with self.assertRaisesRegex(RuntimeError, "silent B release"):
                record(Program(2, (p.slots[0], last)))
        with self.assertRaises(RuntimeError):
            listener(2, B, 1)

    def test_existing_transcripts(self):
        rng = Random(301)
        b = Clock(3)
        r = Layout(2, 1)
        for p in (b.load(5) + b.gate(0, 6, 9) + b.observe(3),
                  r.program(3, [(0, 3, 2, 1)], 0), path(7, cut=True).flow()):
            streams = [tuple(rng.randrange(4) for _ in p.slots) for _ in range(3)]
            self.consistent(p, tap(p, streams, local_enables=True), True)
        with self.assertRaisesRegex(RuntimeError, "local enables"):
            tap(path(5).flow(), [(BOTH,)*5])
        with self.assertRaisesRegex(RuntimeError, "times"):
            tap(b.load(0), [[A]])

    def test_pending_is_different(self):
        # The same two empty snapshots hide a pending B at just one site.
        final = []
        for b in (0, 1):
            p = Program(2, (Slot(b=Vote(2*b)), Slot()))
            self.assertIsNone(snapshot(p.report().votes))
            q = tap(p, [(B, A)])
            end = q + Program(3, (Slot(a=Vote(1, 4), expire=B),))
            self.assertEqual(q.report().finish.late, b << 2)
            final.append(end.report().finish)
            t = end.split("1")
            end.check(t, simulate(t), "1")
        self.assertEqual(final, [Holds(4), Holds()])

    def test_fusion_before_tapping(self):
        p = schedule(2, (Slot(b=Vote(1)), Slot(a=Vote(2)), Release(B)))
        self.assertEqual(len(p.slots), 2)
        c = record(p, [(B, 0)])
        self.assertEqual(self.consistent(p, c, True), Holds())
