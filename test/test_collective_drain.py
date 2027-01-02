"""Check the inverse timing map using direct, clock-by-clock tail steps."""
from itertools import combinations, product
from pathlib import Path
from random import Random
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import bursts, drain as d, feedback as f


def direct(s, left, right):
    """Last release of C is permanent. Last release of E is one fetch tick."""
    c, e, u, v, a, b = s
    dc = de = None
    for t in range(24*(left+right+1)):
        if not left and c == 4:
            dc = t+2
        if not right and e == 2:
            de = t+2
        if dc and de:
            return dc, de
        pulse = (c <= 4 if not left else 1 <= c <= 4)
        fetch = (e == 2 if not right else 1 <= e <= 2)
        if not c and not v and left:
            c, left = 5, left-1
        else:
            c = max(0, c-1)
        if not e and u and right:
            e, right = 10, right-1
        else:
            e = max(0, e-1)
        u, v, a, b = a, b, pulse, fetch
    raise AssertionError("Tail did not finish")


class Drain(unittest.TestCase):
    def test_fixed_schedule(self):
        from collective.weighted_pins import common_setup
        from collective.ring import Ring
        budgets, words = common_setup()
        self.assertEqual((budgets, len(set(words)), set(map(len, words))), ((29, 16), 36, {34}))
        states, _ = f.graph()
        seen = {}
        for i, w in enumerate(words):
            end, _, (c, e) = Ring(1).counted(w[1:], f.FIRST)
            self.assertEqual(end, states[i])
            l, r = budgets[0]-c, budgets[1]-e
            key = d.ROWS[i].key
            times = direct(end, l, r)
            self.assertEqual(times, (59+key, 70+key))
            seen.setdefault(times, set()).add(i)
            self.assertEqual(d.decode(*times, (i,)), (i, l, r))
        self.assertEqual(len(seen), 12)
        self.assertEqual(sum(len(s)*(len(s)-1)//2 for s in seen.values()), 52)
        self.assertTrue(all(len(s.intersection(d.FULL)) == 1 for s in seen.values()))

    def test_prefix_and_clocks(self):
        states = f.graph()[0]
        self.assertEqual(len(d.ROWS), len(states))
        for i, (s, row) in enumerate(zip(states, d.ROWS, strict=True)):
            a = b = 0
            p = s
            for _ in range(row.join):
                a += int(not p.c and not p.v)
                b += int(not p.e and p.u)
                p = f.tick(p, 0)
            self.assertEqual((p, a, b), (f.PHASES[0], row.spent_c, row.spent_e))
            for l, r in product(range(1, 14), range(1, 10)):
                result = direct(s, l, r)
                self.assertEqual(result, row.delays(l, r))
                self.assertEqual(d.decode(*result, (i,)), (i, l, r))

    def test_capacity(self):
        self.assertEqual({d.ROWS[i].key for i in d.FULL}, set(range(12)))
        rng = Random(26500)
        for i in d.FULL:
            for left, right in [(1, 65535), (65535, 1), (65535, 65535)] + [
                    (rng.randint(1, 65535), rng.randint(1, 65535)) for _ in range(300)]:
                x, y = d.ROWS[i].delays(left, right)
                self.assertEqual(d.decode(x, y, d.FULL), (i, left, right))

    def test_collisions(self):
        for i, j in combinations(range(36), 2):
            a, b = d.ROWS[i], d.ROWS[j]
            if a.key != b.key:
                continue
            pair = 59+a.key, 70+a.key
            for k in (i, j):
                s, l, r = d.decode(*pair, (k,))
                self.assertEqual(s, k)
                self.assertEqual(direct(f.graph()[0][k], l, r), pair)
            with self.assertRaisesRegex(RuntimeError, "Ambiguous"):
                d.decode(*pair, (i, j))

    def test_calendar_specialization(self):
        for x in bursts.witnesses(41):
            answer = n, runs, last = bursts.statistics(x)
            pair = bursts.delays(*answer)
            self.assertEqual(d.decode(*pair, (0, 14)), (14*last, 1+n+runs-last, 1+runs))
            self.assertEqual(d.charges(*pair, bursts.credits(41), (0, 14)),
                             (14*last, 248-n-runs+last, 125-runs))

    def test_impossible(self):
        for pair in ((0, 0), (5, 20), (5, 21.0), (-1, 2)):
            with self.assertRaises(RuntimeError):
                d.decode(*pair, d.FULL)
        with self.assertRaisesRegex(RuntimeError, "remaining"):
            d.charges(5, 21, (1, 0))
