from collections import Counter
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.admissions import Jobs
from collective.flow import Holds, Program, Slot, Vote
from collective.flow_choice import banks, block
from collective.flow_cut import Failure, fuse, infer
from collective.flow_register import mask
from collective.flow_repair import priority
from collective.flow_route import unmetered


def trees(n):
    yield block(n)
    for k in range(1, n):
        for a, b in product(trees(k), trees(n-k)):
            yield a.both(b)
            yield a.prefer(b)


def batch(plan, x):
    y = x
    for v in plan.batch:
        if x & v.speakers:
            y &= ~v.listeners
    return y


def tables(n):
    """All greedy functions on this labeled graph, not using the static test."""
    for rows in product(*(range(1 << j) for j in range(n))):
        yield tuple(Jobs(rows, x).schedule()[0] for x in range(1 << n)), rows


def exhaustive(n, slots):
    """Optional direct enumeration of all labeled rectangles including overlaps."""
    if (n, slots) not in ((2, 2), (3, 3), (4, 2)):
        raise ValueError("Unbudgeted size")
    seen = Counter()
    u = mask(n)
    graphs = dict(tables(n))
    alphabet = [Slot(a=Vote(s, d)) for s in range(1 << n) for d in range(1 << n)]
    for word in product(alphabet, repeat=slots):
        p = Program(n, word)
        y = tuple(p.report(Holds(u ^ x)).finish.ready(u) for x in range(1 << n))
        expected = graphs.get(y)
        actual = infer(p)
        if isinstance(actual, Failure):
            if expected is not None:
                raise RuntimeError(f"Rejected valid {word} {expected} {actual}")
            # Against the empty graph, either another failure or an earlier pair mismatch.
            bad = infer(p, (0,)*n)
            if not isinstance(bad, Failure) or not ((bad.requests ^ y[bad.requests]) >> bad.job & 1):
                raise RuntimeError(f"False witness {word} {bad}")
            if actual.reason == "shortcut":
                rows = tuple(sum(1 << i for i in range(j)
                                 if not y[1 << i | 1 << j] >> j & 1) for j in range(n))
                v = Jobs(rows, actual.requests).schedule()[0]
                if not ((v ^ y[actual.requests]) >> actual.job & 1):
                    raise RuntimeError(f"False triple {word} {actual}")
            seen[actual.reason] += 1
        elif expected != actual:
            raise RuntimeError(f"Wrong graph {word} {expected} {actual}")
        else:
            seen["valid"] += 1
    return dict(seen)


class Choice(unittest.TestCase):
    def test_every_tree(self):
        for n in range(1, 6):
            u = mask(n)
            for q in trees(n):
                p = q.program()
                rows = infer(p)
                self.assertIsInstance(rows, tuple)
                self.assertEqual(q.n, n)
                words = set()
                for x in range(u+1):
                    z = p.report(Holds(u ^ x))
                    y = q.select(x)
                    self.assertEqual(z.finish, Holds(u ^ y))
                    self.assertEqual(Jobs(rows, x).schedule()[0], y)
                    self.assertEqual(batch(q, x), y)
                    words.add(z.votes)
                self.assertLessEqual(q.teams, len(words))
                self.assertLessEqual(len(words), 1 << len(q.votes))

    def test_prices(self):
        for width, a, b, t in ((4, 103, 2048, 11), (8, 231, 32768, 15)):
            q = banks(8, 4, width)
            self.assertEqual((len(q.batch), q.teams, len(q.votes)), (a, b, t))
            self.assertEqual(q.select(mask(q.n)), sum(1 << (width*j) for j in range(4)))
            self.assertIsInstance(infer(q.program()), tuple)

    def test_certificates(self):
        self.assertEqual(sum(exhaustive(2, 2).values()), 256)
        a, b = (0, 0, 2), (0, 1, 0)
        self.assertEqual(fuse(a, b), Failure(7, 2, "shortcut"))
        self.assertEqual(fuse(b, a), unmetered(priority((0, 1, 2), 3)))
        self.assertEqual(infer(unmetered(priority(a, 3)), b), Failure(3, 1, "edge"))
        for x in range(8):
            p = priority(b, 3) + priority(a, 3)
            self.assertEqual(p.report(Holds(7 ^ x)).finish, fuse(b, a).report(Holds(7 ^ x)).finish)
        with self.assertRaises(RuntimeError):
            infer(Program(1, (Slot(expire=2),)))
        with self.assertRaises(RuntimeError):
            infer(Program(1, (Slot(b=Vote(0)),)))
        with self.assertRaises(RuntimeError):
            infer(Program(1, (Slot(sample=1),)))
        with self.assertRaises(RuntimeError):
            fuse(a, (0,))
        with self.assertRaises(RuntimeError):
            block(0)
