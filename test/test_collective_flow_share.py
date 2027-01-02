from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import A, B, BOTH, Ballot, Program, Pulse, Quiet, Slot, Vote
from collective.flow_capture import PHASES, two
from collective.flow_share import ABSENT, ANY, HELD, LABELS, NO_VOTE, RENEW, Port, combine, place, profile
from collective.flow_windows import PORTS, witness


def phases(p):
    return tuple(s.phase for s in p.split("0"*(p.questions+1)).run())[:-1]


def paid(test, plan, *args):
    merged = plan.select(*args)
    m = merged.report()
    cursor = 0
    for family, index in zip(plan.families, args, strict=True):
        p = family[index]
        r = p.report()
        cut = slice(cursor, cursor+p.sites)
        test.assertEqual((m.holds[cut], m.offers[cut]), (r.holds, r.offers))
        for v, joint, op in zip(r.votes, m.votes[plan.alignment:], p.expanded(), strict=True):
            test.assertEqual(v & op.sample, joint & op.sample)
        cursor += p.sites
    policy = "1"+"0"*merged.questions
    t = merged.split(policy)
    test.assertEqual(merged.check(t, simulate(t), policy), m)
    return merged


class Sharing(unittest.TestCase):
    def test_alphabet(self):
        for a, b in product(PORTS, repeat=2):
            programs = [witness(a, b, late) for late in (False, True)]
            for fine in (False, True):
                self.assertEqual(profile(programs, fine=fine)[-2:], (a, b))
        self.assertEqual(len({tuple(a.settings(b) for b in PORTS) for a in PORTS}), 11)
        self.assertEqual(len({tuple(bool(a.settings(b)) for b in PORTS) for a in PORTS}), 8)
        for v in (0, 4, 5, 8, False):
            with self.assertRaises(RuntimeError):
                Port(False, True, v)

    def test_compose(self):
        def prod(x, y):
            return None if x is None or y is None else combine(x, y)
        for x, y, z in product(range(len(LABELS)), repeat=3):
            xy = prod(x, y)
            self.assertEqual(xy, prod(y, x))
            self.assertEqual(prod(xy, z), prod(x, prod(y, z)))
            self.assertEqual(prod(xy, z) is not None,
                             None not in (xy, prod(x, z), prod(y, z)))
        held = Port(False, True, HELD)
        certain = Port(True, False, ANY)
        self.assertEqual(held.settings(held), RENEW)
        self.assertEqual(held.settings(certain), NO_VOTE)
        self.assertEqual(held.settings(Port(False, True, ABSENT)), 0)

    def test_samples(self):
        a = tuple(Program(1, (Slot(a=Vote(i), sample=A),)) for i in range(2))
        b = tuple(Program(1, (Slot(b=Vote(i), sample=B),)) for i in range(2))
        plan = place(a, b)
        for i, j in product(range(2), repeat=2):
            p = paid(self, plan, i, j)
            self.assertEqual(p.slots[0].sample, BOTH)
            self.assertEqual(p.report().count, i & j)
        with self.assertRaisesRegex(RuntimeError, "slot 0 A"):
            place(a, a)

    def test_declaration_and_padding(self):
        p = Program(1, (Slot(a=Vote(1, 1)), Slot(expire=A)))
        q = Program(1, (Slot(a=Vote(1)), Slot(b=Vote(1))))
        pad = place((p,), (q,))
        self.assertEqual(pad.alignment, 1)
        result = paid(self, pad, 0, 0)
        self.assertEqual(result.slots[0], Pulse())
        with self.assertRaisesRegex(RuntimeError, "quiet A"):
            Program(2, result.slots[1:])
        self.assertEqual(place((p,), (Program(1, (Slot(), Slot(b=Quiet()))),)).alignment, 0)
        self.assertEqual(place((p,), (Program(1, (Slot(), Slot(b=Vote(0)))),)).alignment, 1)

    def test_precision(self):
        p = Program(1, (Slot(b=Vote(1, 1)), Slot()))
        q = Program(1, (Slot(), Slot(b=Vote(1))))
        self.assertEqual(phases(p), ((6,), (7,)))
        r = paid(self, place((p,), (q,)), 0, 0)
        self.assertEqual(phases(r), ((6, 0), (6, 0)))
        with self.assertRaisesRegex(RuntimeError, "slot 1 B"):
            place((p,), (q,), fine=True)

    def test_correlated_pairs(self):
        pair = (Program(1, (Slot(a=Vote(1)),)), Program(1, (Slot(a=Quiet(1)),)))
        for v in pair:
            paid(self, place((v,), (v,)), 0, 0)
        with self.assertRaisesRegex(RuntimeError, "slot 0 A"):
            place(pair, pair)

    def test_damage_heals(self):
        a, b = (Program(1, (Slot(a=v), Slot(expire=BOTH))) for v in (Vote(1), Quiet(1)))
        joint = Program(2, (Slot(a=Vote(1, 2)), Slot(expire=BOTH)))
        self.assertEqual(phases(joint), ((0, 4), (0, 0)))
        self.assertEqual(a.report().holds+b.report().holds, (0, 0))
        self.assertEqual(joint.report().holds, (0, 1))
        with self.assertRaisesRegex(RuntimeError, "slot 0 A"):
            place((a,), (b,))

    def test_pair_readout(self):
        family = tuple(two(p).program for p in PHASES)
        with self.assertRaisesRegex(RuntimeError, "Conflict"):
            place(family, family)

    def test_invalid(self):
        a = Program(1, (Slot(),))
        for family in ((), (None,), (a, Program(2, (Slot(),))),
                       (a, Program(1, (Slot(expire=B),))),
                       (a, Program(1, (Slot(sample=A),))),
                       (Program(1, (Ballot(Vote(0)),)),)):
            with self.assertRaises(RuntimeError):
                place(family)
        with self.assertRaisesRegex(RuntimeError, "durations"):
            place((a,), (a+a,))
        with self.assertRaisesRegex(RuntimeError, "input"):
            place((a,)).select(-1)
