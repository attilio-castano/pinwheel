"""One fixed dictionary, all program choices carried by local masks."""

import sys
import unittest
from itertools import product
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import duplex, duplex_raw
from collective.flow import A, B, Holds, Program, Pulse, Vote
from collective.flow_binary import Binary, Clock, Instruction, Write, branch, lookup


class BinaryWords(unittest.TestCase):
    def shape(self, bank, p):
        self.assertEqual(bank.n, p.sites)
        markers = []
        for op in p.expanded():
            a = op.lower()
            self.assertEqual((a.a, a.b), (a.d, a.e))
            self.assertEqual(a.a ^ a.b, bank.u)
            self.assertIn(a.keep, (A, B))
            markers.append(a.keep)
        if isinstance(bank, Clock):
            self.assertEqual(markers, [A, B, B, B, A]*(len(markers)//5))

    def test_timing_matters(self):
        # Issuing B(01) on R(01) loses the distinction between two old A phases
        # if the simulator forgets phase 5. The silent site does not listen at B.
        a = duplex.Action(2, 1, 2, 1, B)
        self.assertEqual([a.next_phase(1, h, False, True) for h in (4, 5)], [0, 6])
        with self.assertRaisesRegex(RuntimeError, "quiet A"):
            Program(2, (Pulse(Vote(2, 2), Vote(1, 1), expire=A),))

    def test_branch_and_charge(self):
        rng = Random(42428)
        for n in (1, 2, 3, 5, 7):
            bank = Clock(n)

            def write():
                return Write(rng.randrange(1 << n), rng.randrange(1 << n))
            steps = [Instruction(rng.choice([None, *range(n)]), write(), write(), k % 3 == 2)
                     for k in range(30)]
            p = bank.compile(steps)
            self.shape(bank, p)
            self.assertEqual(len(p.slots), 155)
            for x in range(1 << n):
                y, flag, charge = x, True, 0
                seen = []
                for op in steps:
                    y, flag = op.apply(y, flag)
                    seen.append(not flag)
                    charge += op.sample and not flag
                r = p.report(Holds(x ^ bank.u))
                self.assertEqual([bool(v & B) for v in r.votes[4:-1:5]], seen)
                self.assertEqual(r.finish, Holds(bank.u ^ y))
                self.assertEqual(r.count, charge)

    def test_input_locality_and_active_low_read(self):
        for cls in Binary, Clock:
            bank = cls(4)
            for x in range(16):
                p = bank.load(x)
                self.shape(bank, p)
                self.assertEqual(p.report().finish, Holds(15 ^ x))
                for i in range(4):
                    q = bank.load(x ^ (1 << i))
                    a, b = p.split("0"), q.split("0")
                    self.assertEqual(a.marker, b.marker)
                    self.assertEqual([j for j in range(4) if a.private(j) != b.private(j)], [i])
                for m in range(1, 16):
                    if cls is Binary and m.bit_count() > 1:
                        continue
                    test = bank.observe(m)
                    self.shape(bank, test)
                    self.assertEqual(len(test.slots), 6 if cls is Binary else 10*m.bit_count())
                    r = (p+test).report()
                    self.assertEqual(r.count, int(not x & m))
                    self.assertEqual(r.finish, Holds(15 ^ x))

    def test_all_gates(self):
        bank = Clock(4)
        for i, sources, truth in product(range(4), range(16), range(16)):
            bit = 1 << i
            if bit & sources:
                continue
            p = bank.gate(i, sources, truth)
            self.shape(bank, p)
            self.assertEqual(len(p.slots), 20*sources.bit_count() if sources else 10)
            for x in range(16):
                index = int(bool(bit & x))+2*bool(sources & x)
                y = (x & ~bit) | (bit if truth >> index & 1 else 0)
                self.assertEqual(p.report(Holds(15 ^ x)).finish, Holds(15 ^ y))

    def test_feedback(self):
        bank = Clock(4)
        table = (0, 9, 1, 8)
        for s, t in product((1, 2, 5, 11), (2, 3, 6, 8)):
            p = bank.compile(lookup(s, t, 9, table, feedback=True))
            self.assertEqual(len(p.slots), 5*(2*s.bit_count()+4*t.bit_count()-2))
            for x in range(16):
                a = int(bool(s & x))
                trial = x & 6 | table[a+2]
                y = x & 6 | table[a+2*bool(t & trial)]
                self.assertEqual(p.report(Holds(x ^ 15)).finish, Holds(y ^ 15))
        # Periodic.alias. A direct copy of bit 1 would leave it clear.
        op = lookup(1, 2, 2, (0, 0, 2, 2), feedback=True)
        self.assertEqual(bank.compile(op).report(Holds(15)).finish, Holds(13))

    def test_all_small_tables(self):
        for cls, n in product((Clock, Binary), (1, 2)):
            bank = cls(n)
            for values in product(range(1 << n), repeat=1 << n):
                p = bank.table(values)
                self.shape(bank, p)
                cap = bank.limit*5 if cls is Clock else (64*n-49) << n
                self.assertLessEqual(len(p.slots), cap)
                for x, y in enumerate(values):
                    self.assertEqual(p.report(Holds(x ^ bank.u)).finish, Holds(y ^ bank.u))

    def test_controls_with_bystanders(self):
        for cls in (Binary, Clock):
            bank = cls(6)
            p = bank.control(5, 2)
            self.shape(bank, p)
            self.assertEqual(len(p.slots), 13 if cls is Binary else 20)
            for x in range(64):
                y = x ^ (4 if x & 32 else 0)
                self.assertEqual(p.report(Holds(63 ^ x)).finish, Holds(63 ^ y))

    def test_fixed_exterior(self):
        bank = Clock(3)
        shape = None
        for values in (list(range(8)), [1]*8, [i ^ 1 for i in range(8)], [1, 2, 4, 3, 5, 6, 1, 2]):
            body = bank.table(values, frames=bank.limit)
            for i in (0, 2):
                p = bank.load(6)+body+bank.observe(1 << i)
                tape = p.split("10")
                outside = tape.marker, tape.measure, tape.strobe, tape.table
                shape = shape or outside
                self.assertEqual(shape, outside)
                self.assertEqual(tape.active, 5*bank.limit+15)
                self.assertEqual(tape.select.index(B), 5*bank.limit+9)
                r = p.check(tape, duplex_raw.simulate(tape), "10")
                self.assertEqual(r.finish, Holds(values[6] ^ bank.u))
                self.assertEqual(r.count, 1-(values[6] >> i & 1))

    def test_internal_decision_survives(self):
        bank = Clock(3)
        # Observe the decision that chooses the write. Later clear the entire register.
        op = branch(3, Write(7, 4), Write(7, 1), sample=True)
        p = bank.compile(op+(Instruction(None, Write(7)),))
        for x in range(8):
            full = bank.load(x)+p
            tape = full.split("10")
            r = full.check(tape, duplex_raw.simulate(tape), "10")
            self.assertEqual(r.finish, Holds(7))
            self.assertEqual(r.count, int(not x & 3))

    def test_reject(self):
        b = Clock(3)
        for case in (lambda: Binary(False), lambda: b.gate(0, 3, 5),
                     lambda: b.gate(3, 1, 6), lambda: b.gate(0, 2, 16),
                     lambda: b.compile((Instruction(2, Write(8)),)),
                     lambda: b.compile((Instruction(4),)), lambda: b.compile((1,)),
                     lambda: b.table([0]*8, frames=0), lambda: b.load(8),
                     lambda: b.control(1, 1), lambda: lookup(1, 2, 3, (0, 1, 2, 3)),
                     lambda: b.observe(0), lambda: Binary(3).observe(3)):
            with self.assertRaises(RuntimeError):
                case()


if __name__ == "__main__":
    unittest.main()
