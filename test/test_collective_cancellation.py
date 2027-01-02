import sys
import unittest
from itertools import combinations, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.cancellation import (Problem, bound, challenge, compress, hard_order, members,
                                     priorities, remaining, request, snake, synthesize, tree)
from collective.duplex import Action, duel, rest
from collective.duplex_raw import simulate


def greedy(order, subset):
    selected = set(members(subset))
    for i, j in order:
        if i in selected and j in selected:
            selected.remove(i)
            selected.remove(j)
    return sum(1 << i for i in selected)


class Cancellation(unittest.TestCase):
    def test_every_order(self):
        choices = set()
        for order in permutations(combinations(range(4), 2)):
            literal = tuple(duel(1 << i, 1 << j) for i, j in order)
            table = request(4, literal)
            choices.add(tuple(table.values()))
            for word in (compress(4, order), synthesize(4, table)):
                self.assertEqual(len(word), 4)
                self.assertEqual(request(4, word), table)
                self.assertEqual([remaining(word, s) for s in range(16)],
                                 [greedy(order, s) for s in range(16)])
        self.assertGreater(len(choices), 15)  # 15 unordered binary trees on 4 labeled leaves.

    def test_non_tree(self):
        word = (duel(1, 2), duel(1, 4), duel(2, 8), duel(5, 10))
        self.assertEqual(tuple(request(4, word).values()), (2, 3, 3, 2))
        self.assertTrue(all(remaining(word, i).bit_count() == i.bit_count() % 2
                            for i in range(16)))

    def test_bad_contacts(self):
        bad = ((Action(1, 0, 1, 0),), (Action(1, 2, 2, 0),), (), (rest(2),))
        for word in bad:
            with self.assertRaises(RuntimeError):
                request(2, word)
        with self.assertRaisesRegex(RuntimeError, "Tied minimum"):
            request(3, (duel(1, 6), duel(2, 4)))
        with self.assertRaisesRegex(RuntimeError, "cycle"):
            # 01 < 02 < 03 < 01.
            synthesize(4, {(0, 1, 2): 2, (0, 2, 3): 3, (0, 1, 3): 1})
        with self.assertRaises(RuntimeError):
            synthesize(3, {(0, 1, 2): 3})
        with self.assertRaises(RuntimeError):
            compress(3, [(1, 0), (0, 1), (0, 2)])

    def test_minimum_and_maximum(self):
        for n in range(1, 11):
            hard, small = challenge(n)
            self.assertEqual(len(hard), bound(n))
            self.assertEqual(len(small), max(0, bound(n)-1))
            rebuilt = synthesize(n, small)
            order = hard_order(n)
            for k, word in enumerate((tree(n), tree(n, balanced=False), hard, rebuilt)):
                self.assertEqual(len(word), n-1 if k < 2 else bound(n))
                request(n, word)
                winners = tuple(remaining(word, i) for i in range(1 << n))
                for i, winner in enumerate(winners):
                    self.assertEqual(winner.bit_count(), i.bit_count() % 2)
                    self.assertFalse(winner & ~i)
                    if k == 2:
                        self.assertEqual(winner, greedy(order, i))

    def test_rectangles(self):
        for p, q in product(range(1, 8), repeat=2):
            n = p+q
            word = snake(p, q)
            self.assertEqual(len(word), p*q)
            table = request(n, word)
            ranks = priorities(n, word)
            path = [(i, j) for i in range(p) for j in range(p, n)[::(-1 if i % 2 else 1)]]
            self.assertEqual([ranks[e] for e in path], list(range(p*q)))
            for a, b in zip(path, path[1:]):
                self.assertNotIn(table[tuple(sorted(set(a+b)))], a)
            if n <= 9:
                for i in range(1 << n):
                    self.assertEqual(remaining(word, i).bit_count(), i.bit_count() % 2)

    def test_packet(self):
        ticks = 0
        for n in range(1, 7):
            for word in (tree(n), challenge(n)[0]):
                for eligible in range(1 << n):
                    t = Problem(n, word, eligible).packet()
                    tr = simulate(t)
                    self.assertEqual(tr.check(t), eligible.bit_count()//2)
                    self.assertEqual(tr.answer, eligible.bit_count() >> 1 & 1)
                    last = t.active*12
                    winner = remaining(word, eligible)
                    for i, (_, d) in enumerate(tr.dates):
                        self.assertEqual(d == t.clear+last+4, bool(winner >> i & 1))
                    ticks += (3*n+6)*t.close
        self.assertLess(ticks, 6_000_000)


if __name__ == "__main__":
    unittest.main()
