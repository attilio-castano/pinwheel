import sys
import unittest
from pathlib import Path
from random import Random

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import hall, hall_cost as cost, hall_search as search


class Hall(unittest.TestCase):
    def test_disjoint(self):
        # Two independent shortages of two. Row zero is full but essential.
        p = hall.Day(12, ((0, 2, 1), (0, 2, 3), (3, 5, 2), (6, 7, 3), (8, 12, 1)))
        self.assertEqual(hall.sets(p.supply, p.rows, p.caps), (4, 11, 15))
        bids, supply = hall.verify_changes(12, p.supply, p.rows, p.caps, (4, 11, 15))
        self.assertEqual(bids, ((-1, 1), (-1, 1), (0, 1), (-1, 1), (0, 0)))
        self.assertEqual(supply, (1, 1, 0, 1, 1, 0, 1, 0, 0, 0, 0, 0))
        self.assertEqual(hall.members(12, p.jobs, hall.returns(12, p.supply, p.jobs)), (11, 15))

    def test_gap(self):
        self.assertFalse(hall.gamma((3, 1)))
        self.assertEqual(hall.greedy_size(3, (3, 1), (1, 1)), 1)
        self.assertEqual(hall.matching(3, (3, 1), (1, 1)), 2)
        hall.certify(3, (3, 1), (1, 1), (2, 1), 0, 3)
        with self.assertRaisesRegex(RuntimeError, "duality"):
            hall.certify(3, (3, 1), (1, 1), (1, 0), 1, 3)
        with self.assertRaisesRegex(RuntimeError, "Infeasible"):
            hall.certify(3, (3, 1), (1, 1), (1, 1), 0, 3)

    def test_small(self):
        self.assertEqual(search.all_rows(2, 2, 2)["ordered"], 15)
        self.assertEqual(search.deadlines(2, 2)["cases"], 400)
        self.assertEqual(search.congruence(4), 14400)
        self.assertEqual(search.messages(5)["separated"], 417)
        for n in (1, 2, 31, 64, 512):
            size, x = cost.maximum(n)
            self.assertEqual(size, cost.count(n, x))

    def test_random(self):
        rng = Random(31754)
        for _ in range(150):
            n, d = rng.randrange(1, 26), rng.randrange(1, 9)
            jobs = tuple(sorted(((*sorted(rng.choices(range(n+1), k=2)), rng.randint(1, n))
                                 for _ in range(d)), key=lambda job: job[1]))
            x = rng.randrange(1 << n)
            p = hall.Day(n, jobs)
            score = hall.sets(x, p.rows, p.caps)
            self.assertEqual(score, hall.cuts(x, p.rows, p.caps))
            self.assertEqual(score[1:], hall.members(n, jobs, hall.returns(n, x, jobs)))
            hall.verify_changes(n, x, p.rows, p.caps, score)
