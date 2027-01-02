from dataclasses import replace
from itertools import product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_install import install
from collective.duplex_raw import simulate
from collective.flow import Program, Vote
from collective.flow_repair import Queue, priority
from streaming_transport import decode_request


def small(n):
    for a in range(1 << (n+1)):
        for b in product(*(range(2 << i) for i in range(n))):
            for e in product(*(range(1 << i) for i in range(n))):
                yield Queue(a, b, e)


def compare3(lo):
    """Optional bounded replay over the three-job cube. Split by the last two marks."""
    if type(lo) is not int or not 0 <= lo <= 3:
        raise ValueError("Choose partition 0 to 3")
    summaries = set()
    ticks = checks = 0
    for q in small(3):
        if q.marks >> 2 != lo:
            continue
        a, b = [q.check(separate=s, raw=simulate) for s in (False, True)]
        if a.votes != b.votes or a.count != b.count:
            raise RuntimeError(f"Different grants for {q}")
        summaries.add(q.reference())
        for r in (a, b):
            ticks += (28*len(r.votes)+36)*(3*len(r.offers)+6)
        checks += 1
    if checks != 2048 or ticks > 50_000_000:
        raise RuntimeError("Unexpected size")
    return dict(partition=lo, cases=checks, networks=2*checks, port_ticks=ticks,
                distinct_pairs=len(summaries))


class Repair(unittest.TestCase):
    def test_small(self):
        for n in (1, 2):
            for job in small(n):
                z = job.check(raw=simulate)
                y = job.check(separate=True, raw=simulate)
                self.assertEqual(z.votes, y.votes)
                self.assertEqual((len(z.offers), len(y.offers)), (n+1, 2*n+1))
                self.assertEqual(len(z.votes), 2*n+1)

    def test_sample_follows_confirmation(self):
        for marks in (0, 3, 4, 8, 16, 31):
            q = Queue(marks, (0, 1, 0, 3), (0, 1, 2, 5))
            for j in range(q.n):
                for separate in (False, True):
                    q.check(separate=separate, sample=j, raw=simulate)

    def test_composition(self):
        rng = Random(3217)
        for n in (3, 4, 8, 15):
            for k in range(24):
                q = Queue(rng.randrange(2 << n), tuple(rng.randrange(2 << i) for i in range(n)),
                          tuple(rng.randrange(1 << i) for i in range(n)))
                ready = q.listen().report()
                self.assertEqual(ready.followed_by(priority(q.rows, n+1).report(ready.finish)),
                                 q.check(raw=simulate if k < 3 else None))
                self.assertEqual(q.check().votes, q.check(separate=True).votes)

    def test_one_bit_all_jobs(self):
        n = 8
        rows = (0,)+tuple(1 << j for j in range(n-1))
        clean = Queue(2, (0,)*n, rows)
        # A private veto, owned by the last site, requires job 0 after all.
        flagged = replace(clean, vetoes=(0,)*(n-1)+(1,))
        a, b = [q.check(sample=n-1, raw=simulate) for q in (clean, flagged)]
        self.assertEqual([a.count, b.count], [1, 0])
        self.assertEqual(a.finish.early ^ b.finish.early, (1 << n)-1)
        fixed = [install(q.program(sample=n-1).split("01")) for q in (clean, flagged)]
        left, right = fixed
        self.assertEqual(left.budget(), right.budget())
        self.assertEqual(left.images, right.images)
        self.assertEqual(left.wires, right.wires)
        changed = []
        for j, (u, v) in enumerate(zip(left.frames, right.frames, strict=True)):
            for (s, x), (t, y) in zip(u, v, strict=True):
                self.assertEqual(s, t)
                if x != y:
                    z = decode_request(x).logical ^ decode_request(y).logical
                    changed.append((j, z))
        self.assertEqual(changed, [(n-1, 1 << 62)])

    def test_an_earlier_reporter_can_be_busy(self):
        q = Queue(4, (1, 0), (0, 0))
        with self.assertRaisesRegex(RuntimeError, "later reporter"):
            replace(q, vetoes=(3, 0))
        with self.assertRaises(RuntimeError):
            priority(q.rows, 3, sample=2)
        # Keep an illegal edge as a raw witness. Job 0 made a B offer
        # in its own slot and cannot also veto job 1 during that hold.
        votes = []
        for separate in (False, True):
            p = q.listen(separate=separate)
            a, b, c = p.slots
            w = Program(p.sites, (a, replace(b, b=Vote(1, b.b.listeners)), c))
            t = w.split("1")
            votes.append(w.check(t, simulate(t), "1").votes)
        self.assertEqual(votes, [(2, 0, 1), (2, 2, 1)])
