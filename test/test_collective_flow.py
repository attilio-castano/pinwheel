import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import duplex, duplex_raw, inhibition
from collective.flow import (A, B, BOTH, Ballot, Holds, Program, Pulse, Release, Round, Slot, Vote,
                             from_sites, rounds, schedule)
from collective.inhibition_raw import simulate as overlap_clock


def hidden(x):
    """Bool indices false and true are masks 1 and 2 in FlowMemory.lean."""
    return (duplex.Action(0, 1, 0, 2*x),
            duplex.Action(1, 0, 2*(not x), 0),
            duplex.rest(A),
            duplex.Action(1, 0, 2*x, 0),
            duplex.Action(0, 1, 0, 0, 0),
            duplex.Action(2, 0, 0, 0))


class Flow(unittest.TestCase):
    def test_timing_counterexample(self):
        reports = []
        for bit in (False, True):
            ops = hidden(bit)
            prefix = duplex.parity(2, ops[:4])
            whole = duplex.Tape(2, ops, (0,)*5+(A,), "0000001")
            a = duplex_raw.simulate(prefix)
            b = duplex_raw.simulate(whole)
            a.check(prefix)
            b.check(whole)
            timed = Program(2, tuple(Pulse(Vote(v.a, v.d) if v.a or v.d else None,
                                           Vote(v.b, v.e) if v.b or v.e else None,
                                           sample=m, expire=BOTH ^ v.keep)
                                     for v, m in zip(ops, whole.select, strict=True)))
            self.assertEqual(timed.split("01"), whole)
            self.assertEqual(timed.check(whole, b, "01").count, b.answer)
            reports.append((a.dates, a.bus, tuple(prefix.run())[-2].phase, b.answer))
        self.assertEqual(reports[0][:2], reports[1][:2])
        self.assertEqual([r[2:] for r in reports], [((0, 5), 0), ((0, 4), 1)])
        with self.assertRaisesRegex(RuntimeError, "during early expiry"):
            Slot(b=Vote(1), expire=A)

    def test_every_contact(self):
        for a, b, d, e in product(range(4), repeat=4):
            if a & b:
                continue
            for keep in range(4):
                op = Pulse(Vote(a, d) if a or d else None, Vote(b, e) if b or e else None,
                           expire=BOTH ^ keep)
                for x, y in product((0, 4, 5, 6, 7), repeat=2):
                    def marked(p, q):
                        return Holds((p in (4, 5))+2*(q in (4, 5)),
                                     (p in (6, 7))+2*(q in (6, 7)))
                    old = marked(x, y)
                    word, speakers, result, carried = old._tick(3, op, (x == 5)+2*(y == 5))
                    if op.ordered:
                        self.assertEqual(old.step(3, op), (word, speakers, result))
                    active = inhibition.live((x, y))
                    left, right = bool(active & a), bool(active & b)
                    self.assertEqual((word, speakers), (left+2*right, active & (a | b)))
                    raw = duplex.Action(a, b, d, e, keep)
                    self.assertEqual(raw, op.lower())
                    u = raw.next_phase(0, x, left, right)
                    v = raw.next_phase(1, y, left, right)
                    self.assertEqual(result, marked(u, v))
                    self.assertEqual(carried, (u == 5)+2*(v == 5))

    def test_seams(self):
        cross = Pulse(b=Vote(1), expire=A)
        for make in (lambda: Program(2, (cross,)),
                     lambda: Program(2, (Slot(a=Vote(0)), cross)),
                     lambda: schedule(2, [Slot(), cross]),
                     lambda: Holds().step(3, cross)):
            with self.assertRaises(RuntimeError):
                make()
        p = Program(2, (Slot(), cross))
        self.assertEqual(p.report(Holds(2)).finish, Holds(0, 2))
        prior = schedule(2, [Slot(Vote(1, 2))])
        later = schedule(2, [Release(B), Slot(Vote(2), sample=A)])
        part = prior.report()
        middle = p.report(part.finish)
        full = prior+p+later
        self.assertEqual(part.followed_by(middle).followed_by(later.report(middle.finish)),
                         full.report())
        t = full.split("01")
        self.assertEqual(full.check(t, duplex_raw.simulate(t), "01").count, 1)
        empty = Program(1, ())
        t = empty.split("1")
        self.assertEqual(empty.check(t, duplex_raw.simulate(t), "1"), empty.report())

    def test_fusion_and_dates(self):
        steps = (Slot(b=Vote(1, 2)), Slot(a=Vote(4, 1), sample=A), Release(B),
                 Slot(a=Vote(2), sample=A))
        short = schedule(3, steps)
        long = schedule(3, steps, fuse=False)
        self.assertEqual((len(short.slots), len(long.slots)), (3, 4))
        x, y = short.report(), long.report()
        self.assertEqual(x.count, 2)
        self.assertEqual((x.finish, x.count, x.offers), (y.finish, y.count, y.offers))
        self.assertEqual(y.holds, tuple(a+b for a, b in zip(x.holds, (1, 1, 0), strict=True)))
        for p in (short, long):
            t = p.split("001")
            self.assertEqual(p.check(t, duplex_raw.simulate(t), "001"), p.report())
        # An empty input at B must take exactly as long as a positive offer.
        for b in (0, 1):
            self.assertEqual(len(schedule(1, [Slot(b=Vote(b)), Release(B)]).slots), 2)

    def test_release_on_a_miss(self):
        # Marker omission can be conditional. Explicit Release can never depend on votes.
        act = Slot(Vote(1), expire=A)
        p = schedule(2, (act, Release(A)))
        self.assertEqual(len(p.slots), 2)
        self.assertEqual(p.report(Holds(2)).finish, Holds())
        self.assertEqual(p.report(Holds(2)).holds, (0, 1))
        self.assertEqual(p.report(Holds(3)).holds, (0, 0))
        self.assertEqual(p.report(Holds(3)).votes, (0, 0))

    def test_rows(self):
        columns = (((A, 0), (A, 0)), ((B, 0), (0, B)),
                   ((A, A), (A, A)), ((A, A), (A, A)))
        p = rounds(zip(*columns), [Round(1, last=B), Round(0, decision=A)])
        self.assertEqual(len(p.slots), 4)
        self.assertEqual(p.report().votes, (A, B, A, A))
        self.assertEqual(p.report().finish, Holds(3))
        t = p.split("001")
        self.assertEqual(p.check(t, duplex_raw.simulate(t), "001"), p.report())
        for f in (lambda: rounds(zip(*columns), [Round(1)]),
                  lambda: rounds(zip(*columns), [Round(3)]),
                  lambda: from_sites([(B, A)], early_only=True),
                  lambda: from_sites([(BOTH, A)]), lambda: Round(0, last=A)):
            with self.assertRaises(RuntimeError):
                f()

    def test_join(self):
        x = schedule(3, [Slot(a=Vote(1, 2))])
        y = schedule(3, [Slot(b=Vote(2, 1), sample=B), Release(A)])
        z = schedule(3, [Slot(a=Vote(2, 4), sample=A), Release(BOTH)])
        self.assertEqual((x+y)+z, x+(y+z))
        head = x.report()
        self.assertEqual(head.followed_by((y+z).report(head.finish)), (x+y+z).report())
        with self.assertRaisesRegex(RuntimeError, "boundary"):
            head.followed_by(y.report())
        self.assertNotEqual((x+y).report().count, (y+x).report().count)

    def test_overlap(self):
        for gate in (False, True):
            p = schedule(3, [Ballot(Vote(1, 2), gate), Ballot(Vote(2, 1))])
            x = p.report()
            t = p.overlap()
            r, = overlap_clock(t)
            self.assertEqual(r.exported, x.count % 2)
            self.assertEqual(p.check_overlap(t, r), x)
            self.assertEqual(t.replies, tuple(a & A for a in x.votes))
            self.assertEqual(r.dates, tuple((t.period+4*(t.active-a)+4, t.clear+12*(t.active-b)+4)
                                             for a, b in zip(x.offers, x.holds, strict=True)))
            u = p.split("010", local_enables=True)
            self.assertEqual(p.check(u, duplex_raw.simulate(u), "010"), x)
            with self.assertRaisesRegex(RuntimeError, "locally known"):
                p.split("010")
        no_cover = schedule(1, [Ballot(Vote(1, 1))]*3)
        self.assertEqual(tuple(x & A for x in no_cover.report().votes), (1, 0, 0))
        with self.assertRaisesRegex(RuntimeError, "Renewal"):
            no_cover.overlap()

    def test_refuse(self):
        empty = Program(1, ())
        for f in (lambda: Vote(-1), lambda: Slot(Vote(1), Vote(1)),
                  lambda: schedule(2, [Slot(b=Vote(0, 4))]), lambda: Release(4),
                  lambda: Slot(sample=True), lambda: Holds(1, 1), lambda: empty.report(Holds(2)),
                  lambda: schedule(2, [Slot(Vote(2))]).overlap(), lambda: empty.split("00"),
                  lambda: empty+Program(2, ()), lambda: Program(1, (Release(B),))):
            with self.assertRaises(RuntimeError):
                f()


if __name__ == "__main__":
    unittest.main()
