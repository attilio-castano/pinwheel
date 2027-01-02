import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.deadlines import (Profile, capacity, common, correlation, frontier,
                                  margin, match, shortage, tune)
from collective.deadline_raw import read
from collective.deadline_table import plan, table


def brute(m, dates, i=1):
    if i > m or not dates:
        return 0
    return max([brute(m, dates, i+1)] + [
        1+brute(m, dates[:j]+dates[j+1:], i+1) for j, x in enumerate(dates) if x <= i])


class Deadlines(unittest.TestCase):
    def test_tiny(self):
        for m in range(1, 5):
            p = Profile(m, 2*m+1, labeled=False)
            for n in range(1, 5):
                for dates in product(range(1, m+2), repeat=n):
                    count = brute(m, dates)
                    self.assertEqual(len(match(dates, m)), count)
                    self.assertEqual(p.locate(dates)[1], (m-count, 0))

    def test_fields(self):
        for d in range(1, 129):
            i = d//2
            for n in (1, 32767):
                lo, hi = margin(d, i, 0, True), capacity(d, i, 0, n)
                for z in (*range(lo-1, lo+4*d+5), *range(hi-4, hi+2)):
                    c = tune(d, i, n, z)
                    self.assertEqual(c is not None, lo <= z <= hi)
                    if c:
                        h = c.meter.credits-2*n+i
                        self.assertEqual(c.meter.stride*h+c.extra, z+c.meter.low-1)
            self.assertIsNone(tune(d, i, 32768, lo))
        for q, low in ((772, 255), (773, 254)):
            c = tune(128, 0, 32767, q)
            self.assertEqual((c.meter.low, c.meter.high, c.extra, c.meter.credits),
                             (low, 510-low, 514, 65535))

    def test_frontiers(self):
        for p in frontier():
            with self.assertRaises(RuntimeError):
                Profile(p.jobs, p.last-1, p.gap, p.labeled)
            epoch, cs = p.prepare(p.jobs)
            self.assertEqual(epoch, p.bound(True))
            self.assertTrue(any(tune(p.base+i, i, p.jobs, epoch-1+p.offset(i)) is None
                                for i in p.ranks))
            self.assertTrue(all(c.extra >= 4 for c in cs))
            self.assertEqual(len(plan(p)), {2: 5, 3: 4, 4: 1}[p.gap])
            keys = set(p.codes.values())
            bad = frozenset(v for v in keys if (v[0]+v[1]) % 3)
            data = table(p, (bad,), epoch, epoch+16)
            for score, key in p.codes.items():
                x = epoch+1-score
                self.assertEqual(data[x:x+min(3, p.gap)], bytes([key in bad])*min(3, p.gap))

    def test_correlations(self):
        for m in (4, 15, 16, 22, 23, 31):
            a, b = correlation(m, False), correlation(m, True)
            self.assertEqual(sorted(a[1]), sorted(b[1]))
            self.assertEqual(shortage(common(a), m), (1, 2))
            self.assertEqual(shortage(common(b), m), (1, 3))

    def test_wave(self):
        p = Profile(4, 9)
        policies = ({(1, 2)}, {(0, 0), (2, 2)})
        clocks = 0
        for pulse, change, i, j in product((False, True), (False, True), range(4), range(4)):
            lags = (i//2, i % 2)
            delays = tuple((j >> (k % 2)) & 1 for k in p.ranks)
            r = read(p, correlation(4, change), lags, delays, policies, pulse=pulse)
            self.assertEqual(r.answer, change)
            clocks += r.length*len(r.counters)
        for p in frontier():
            for change in (False, True):
                delays = tuple(i % 2 for i in p.ranks)
                vetoes = ({p.key(1, 2)},)
                r = read(p, correlation(p.jobs, change), (1, 0), delays, vetoes)
                self.assertEqual(r.answer, change and p.labeled)
                clocks += r.length*len(r.counters)
        self.assertLess(clocks, 35_000_000)

    def test_missed_margin(self):
        p = Profile(23, 127, 2)
        teams, delays, bad = correlation(p.jobs, True), (1,)*24, ({(1, 2)},)
        good = read(p, teams, (0, 1), delays, bad)
        late = read(p, teams, (1, 1), delays, bad, wrong=True)
        self.assertEqual((good.answer, late.answer, late.at-good.at), (True, False, 1))
