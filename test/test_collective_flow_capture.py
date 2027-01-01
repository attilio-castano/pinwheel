from collections import Counter, deque
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import flow_capture as capture
from collective.duplex_raw import simulate
from collective.flow import A, B, Program, Pulse, Slot, Vote
from collective.flow_synthesis import action


def transformations(pilot=False):
    """Each code encodes source in the low two bits and receiver in the high two."""
    for a, b, c in product(range(3), range(3), range(3) if pilot else [0]):
        votes = [c | (a if x % 4 == 0 else 0) | (b if x < 4 else 0) for x in range(16)]
        for k, u, v in product(range(4), repeat=3):
            table = tuple(action(w, k, u)[x % 4] + 4*action(w, k, v)[x//4]
                          for x, w in enumerate(votes))
            yield (a, b, c, k, u, v), table


def search(pilot=False):
    """Arbitrary depth, variable output encoding. Drop a prefix only on exact collision."""
    actions = {}
    for command, table in transformations(pilot):
        actions.setdefault(table, command)
    initial = frozenset(range(4))
    seen = {initial: ()}
    todo = deque(seen)
    steps = 0
    while todo:
        state = todo.popleft()
        direct = {int(x % 4 == 0)+2*int(x < 4) for x in state if x % 4 != 3 and x < 12}
        if len(direct) == 4:
            return len(actions), len(seen), steps, seen[state]
        for table, command in actions.items():
            steps += 1
            out = frozenset(table[x] for x in state)
            if len(out) == 4 and out not in seen:
                seen[out] = seen[state]+(command,)
                todo.append(out)
    return len(actions), len(seen), steps, None


def check(phases, wait, raw=False):
    y = capture.encode(phases)
    n = len(phases)
    variants = []
    for pilot in (False, True):
        p = capture.session(phases, wait, pilot=pilot)
        r = p.report()
        q = p.program
        if p.finish.decode(r.finish) != y or len(q.slots) != 2*n+6+wait:
            raise RuntimeError(f"Lost {phases} at {wait}")
        if r != capture.session(phases, wait, pilot=pilot, common=True).report():
            raise RuntimeError("Common A listener changed the report")
        if raw:
            tape = q.split("1")
            q.check(tape, simulate(tape), "1")
        variants.append(r)
    a, b = variants
    early = any(j in (4, 5) for j in phases)
    extra = ([int(j != 5) for j in phases] + [int(j != 0) for j in phases]
             + [3+2*int(j in (4, 5)) for j in phases])
    if (a.votes != b.votes[:-2]+(2*early, 1) or b.votes[-2:] != (2, 1)
            or a.holds+(0,) != b.holds or b.offers[-1] != 2*n+6+wait
            or tuple(x-t for x, t in zip(a.offers, b.offers[:-1], strict=True)) != tuple(extra)):
        raise RuntimeError(f"Unexpected read difference {phases}, {a}, {b}")
    return a.votes[-2:], sum(a.offers)-sum(b.offers), sum(a.holds)-sum(b.holds)


def compare(n):
    changes = Counter()
    for phases in product((0, 4, 5, 6), repeat=n):
        for wait in (0, 1, 4):
            changes[check(phases, wait)] += 1
    return changes


class Capture(unittest.TestCase):
    def test_small(self):
        for n in range(1, 4):
            for k, phases in enumerate(product(capture.PHASES, repeat=n)):
                check(phases, k % 3, raw=k % 7 == 0)

    def test_hidden_bit(self):
        a, b = [capture.session((i,), 2, common=True).program for i in (4, 5)]
        self.assertEqual(a.slots[1:], b.slots[1:])
        self.assertEqual(a.report().votes, b.report().votes)
        self.assertEqual(a.report().finish.early ^ b.report().finish.early, 1)
        self.assertEqual(a.report().finish.late, 0)
        first = Program(3, a.slots[:5])
        other = Program(3, b.slots[:5])
        self.assertEqual(first.report().finish, other.report().finish)
        for p in (a, b):
            q = Program(3, p.slots[:3]+(Slot(),)+p.slots[4:]+(Slot(a=Vote(1), sample=A),))
            tape = q.split("01")
            self.assertEqual(q.check(tape, simulate(tape), "01").count, 1)
        with self.assertRaisesRegex(RuntimeError, "quiet A"):
            Program(3, tuple(capture.read(1, False)))

    def test_pair(self):
        for z, bits in zip(capture.PHASES, (2, 1, 3, 0, 0), strict=True):
            for wait in (0, 1, 31):
                p = capture.two(z, wait)
                self.assertEqual(p.result(), bits)
                t = p.program.split("1")
                self.assertEqual(p.report(), p.program.check(t, simulate(t), "1"))
        for wait in (0, 1, 9, 64):
            s, t = (capture.delayed(v, wait) for v in (False, True))
            a, b = s.program, t.program
            self.assertEqual(a.slots[1:], b.slots[1:])
            self.assertEqual(Program(2, a.slots[:-3]).report(), Program(2, b.slots[:-3]).report())
            self.assertEqual((s.result(), t.result()), (3, 1))
            self.assertEqual(s.report().votes[:-1], t.report().votes[:-1])
            self.assertEqual((s.report().count, t.report().count), (0, 1))
            left, right = a.split("01"), b.split("01")
            def private(c):
                return c.private(0)+c.private(1)
            changed = [j for j, (x, y) in enumerate(zip(private(left), private(right), strict=True))
                       if x != y]
            self.assertEqual(changed, [3])
            for p in (a, b):
                tape = p.split("01")
                p.check(tape, simulate(tape), "01")
        for pilot in (False, True):
            self.assertEqual(len(search(pilot)[3]), 3)

    def test_overlap_is_not_parallelism(self):
        p = capture.paint(4, (6, 5))
        w = Program(4, p.slots+(
            Slot(Vote(12), Vote(3, 12), expire=B),
            Pulse(Vote(3, 15), Vote(12), expire=A | B),
            Slot(Vote(3, 12), expire=B)))
        tape = w.split("1")
        self.assertEqual(w.check(tape, simulate(tape), "1").finish.ready(w.group), 0)
        self.assertEqual(capture.two(5).result(), 3)

    def test_invalid(self):
        for value in ((), (1,), (8,), (False,)):
            with self.assertRaises(RuntimeError):
                capture.session(value)
        with self.assertRaises(RuntimeError):
            capture.session((0,), -1)
