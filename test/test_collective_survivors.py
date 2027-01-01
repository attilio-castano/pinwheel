"""Compare the synthesis algorithms with direct execution on small domains."""

import sys
import unittest
from collections import deque
from itertools import combinations, permutations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.cancellation import (Problem, bound, challenge, priorities, remaining, request,
                                     singleton, tree)
from collective.duplex import Action, duel
from collective.duplex_raw import simulate
from collective.survivors import decode, encode, normalize, order, pack, scores, serial, unpack
from collective.survivor_search import by_code, shortest


def census(n, arbitrary):
    """BFS on full maps (initial attendance -> survivors), no pair scheduling tests."""
    size = 1 << n
    initial = tuple(range(size))
    masks = []
    for a, b in product(initial, repeat=2):
        if a & b:
            continue
        if arbitrary:
            masks.extend((a, b, d, e) for d, e in product(initial, repeat=2))
        else:
            masks.append((a, b, b, a))
    actions = {tuple(k & ~(d if a & k else 0) & ~(e if b & k else 0)
                     for k in initial) for a, b, d, e in masks}
    triples = [sum(1 << i for i in t) for t in combinations(range(n), 3)]
    even = [i for i in initial if i.bit_count() % 2 == 0]
    odd = [i for i in initial if i.bit_count() % 2]
    todo = deque([(initial, 0)])
    seen = {initial}
    costs = {}
    work = 0
    while todo:
        state, depth = todo.popleft()
        if all(bool(x) == bool(i.bit_count() % 2) for i, x in enumerate(state)):
            if any(x.bit_count() > 1 for x in state):
                raise AssertionError("Odd input has multiple survivors")
            choices = tuple(state[t].bit_length()-1 for t in triples)
            costs.setdefault(choices, depth)
        if depth == bound(n):
            continue
        work += len(actions)
        if work > 1_000_000:
            raise AssertionError("Exceeded direct comparison budget")
        for f in actions:
            after = tuple(f[k] for k in state)
            if after in seen:
                continue
            seen.add(after)
            # Equal states are indistinguishable under every common suffix.
            if {after[k] for k in even}.isdisjoint(after[k] for k in odd):
                todo.append((after, depth+1))
    return costs


class Survivors(unittest.TestCase):
    def test_independent_cost(self):
        for n in range(1, 5):
            costs = census(n, arbitrary=n <= 3)
            keys = tuple(combinations(range(n), 3))
            for partial in product(*[(None, *k) for k in keys]):
                ask = {k: v for k, v in zip(keys, partial) if v is not None}
                possible = [cost for table, cost in costs.items()
                            if all(v is None or v == a for v, a in zip(partial, table))]
                if not possible:
                    with self.assertRaisesRegex(RuntimeError, "cycle"):
                        shortest(n, ask)
                    continue
                result = shortest(n, ask)
                self.assertEqual(len(result.word), min(possible))
                answer = request(n, result.word)
                self.assertTrue(all(answer[k] == v for k, v in ask.items()))
                if None not in partial:
                    exact = by_code(n, encode(n, result.word))
                    self.assertEqual(len(exact.word), min(possible))
                    self.assertEqual(request(n, exact.word), ask)

    def test_all_orders(self):
        edges = tuple(combinations(range(4), 2))
        seen = {}
        for seq in permutations(edges):
            word = tuple(singleton(i, j) for i, j in seq)
            num = encode(4, word)
            table = request(4, word)
            digits = tuple(sum(i in t and j in t and z not in (i, j)
                               for t, z in table.items()) for i, j in edges)
            self.assertEqual(unpack(4, num), digits)
            self.assertEqual(pack(4, digits), num)
            self.assertEqual(seen.setdefault(num, table), table)
            self.assertEqual(request(4, decode(4, num)), table)
        self.assertEqual(len(seen), len(census(4, arbitrary=False)))
        for i in range(3**6):
            if i not in seen:
                with self.assertRaises(RuntimeError):
                    decode(4, i)

    def test_queue_order(self):
        rankings = ((2, 3, 1), (3, 2), (3,), ())
        word = serial(rankings)
        equivalent = decode(4, encode(4, word))
        for start in range(16):
            live = {i for i in range(4) if start & (1 << i)}
            for i, row in enumerate(rankings):
                if i in live:
                    for k in row:
                        if k in live:
                            live.difference_update((i, k))
                            break
            result = sum(1 << i for i in live)
            self.assertEqual(remaining(word, start), result)
            self.assertEqual(remaining(equivalent, start), result)

    def test_receipts_and_lengths(self):
        for n in range(2, 7):
            hard, subset = challenge(n)
            self.assertEqual(len(shortest(n, subset).word), bound(n))
            for word, target in ((tree(n), n-1), (hard, bound(n))):
                result = by_code(n, encode(n, word))
                self.assertEqual(len(result.word), target)
                for start in (0, 1, (1 << n)-2, (1 << n)-1):
                    tape = Problem(n, result.word, start).packet()
                    self.assertEqual(simulate(tape).check(tape), start.bit_count()//2)
                    self.assertEqual(remaining(result.word, start), remaining(word, start))

    def test_normalize(self):
        # Both can speak without any drop. Removing this slot's offers changes
        # the raw count of bilateral pulses, but no member's removal date.
        for op in (Action(1, 2, 0, 0), Action(1, 2, 2, 1)):
            word = (op, duel(1, 2), Action(1, 0, 2, 0), duel(3, 4))
            normal = normalize(3, word)
            self.assertEqual(priorities(3, normal), priorities(3, word))
            for s in range(8):
                for i in range(len(word)+1):
                    self.assertEqual(remaining(word[:i], s), remaining(normal[:i], s))
        self.assertEqual(normalize(2, (Action(1, 2, 0, 0), duel(1, 2)))[0], duel(0, 0))

    def test_rejection(self):
        with self.assertRaisesRegex(RuntimeError, "Tied"):
            scores(3, (duel(1, 6), duel(2, 4)))
        with self.assertRaisesRegex(RuntimeError, "One-way"):
            normalize(2, (Action(1, 0, 2, 0),))
        with self.assertRaisesRegex(RuntimeError, "budget"):
            shortest(4, {}, cap=1)
        with self.assertRaisesRegex(RuntimeError, "cycle"):
            shortest(4, {(0, 1, 2): 2, (0, 2, 3): 3, (0, 1, 3): 1})
        for invalid in (-1, 3**6, False, 1.2):
            with self.assertRaises(RuntimeError):
                unpack(4, invalid)
        for invalid in ((0, 1), (0, -1, 0), (1, 1, 0), (0, 0, 0)):
            with self.assertRaises(RuntimeError):
                order(3, invalid)
        with self.assertRaises(RuntimeError):
            serial(((1, 1), (2,), ()))
        with self.assertRaises(RuntimeError):
            by_code(9, 0)


if __name__ == "__main__":
    unittest.main()
