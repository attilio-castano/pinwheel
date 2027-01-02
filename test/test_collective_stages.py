import sys
import unittest
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import stages_pins as pins
from collective.sample_line import predict
from collective.stages import Calendar, classes, optimal, resolve, service, support


def words(n):
    return map("".join, product("01", repeat=n))


def subsequences(word, k, phase=0):
    """Keep every reachable prefix length, even after a voluntary skip."""
    lengths = {0}
    for j, b in enumerate(word):
        if b == "0":
            lengths.update({i+1 for i in lengths if (i+phase) % k == j % k})
    return max(lengths)


def exhaustive(word, k):
    """All strict assignments in the full date range, followed by a band check."""
    for n in range(k, -1, -1):
        for dates in combinations(range(len(word)//k+k-1), n):
            if all(0 <= d-i < len(word)//k and word[(d-i)*k+i] == "0"
                   for i, d in enumerate(dates)):
                return n


class Stages(unittest.TestCase):
    def observe(self, grid, rows, lags):
        model = predict(tuple(grid.encode(w) for w in rows), lags, grid.rates, grid.credits,
                        4*grid.size)
        self.assertEqual(grid.read(*model.relative), grid.answer(rows))
        return len(grid.rates)*len(model.low)

    def test_words(self):
        ticks = 0
        for k in range(1, 13):
            for frames in range(1, 12//k+1):
                for word in words(k*frames):
                    score = optimal(word, k)
                    if len(word) <= 9:
                        self.assertEqual(score, exhaustive(word, k))
                    for pad in (True, False):
                        grid = Calendar(k, frames, pad)
                        oracle = subsequences(grid.encode(word), grid.stride)
                        self.assertEqual(grid.answer([word]), (word.count("0"), score, oracle))
                        ticks += self.observe(grid, (word,), (1,))
        self.assertLess(ticks, 24_000_000)

    def test_pairs(self):
        ticks = 0
        for k, f in ((2, 3), (3, 2), (2, 2)):
            for pair in product(words(k*f), repeat=2):
                for pad, a, b in product(range(2), repeat=3):
                    grid = Calendar(k, f, bool(pad))
                    ticks += self.observe(grid, pair, (a, b))
        self.assertLess(ticks, 10_000_000)

    def test_messages(self):
        for k, f in ((1, 4), (2, 3), (3, 2), (2, 2), (4, 1)):
            table = {}
            coupled = set()
            for x in words(k*f):
                merged = [resolve((x, y)) for y in words(k*f)]
                message = support(x, k)
                scores = tuple(optimal(w, k) for w in merged)
                self.assertEqual(table.setdefault(message, scores), scores)
                coupled.add(tuple(w.count("0") for w in merged))
            self.assertEqual(len(set(table.values())), len(table))
            self.assertEqual(len(table), classes(k, f))
            self.assertEqual(len(coupled), 2**(k*f))

    def test_arbitrary_lengths(self):
        for n in range(9):
            for word in words(n):
                for k in range(1, 9):
                    for q in range(k):
                        self.assertEqual(service(word, k, q), subsequences(word, k, q))

    def test_boundaries(self):
        for args in ((0, 2), (64, 1, True), (3, 0), (1, 65536)):
            with self.assertRaises(RuntimeError):
                Calendar(*args)
        self.assertEqual(Calendar(63, 1, True).rates, (4, 256))
        grid = Calendar(64, 1023)
        for word, m in zip(pins.halves(grid), (32704, 64), strict=True):
            rows = pins.distribute(word, (0, 1), 2)
            self.assertEqual(grid.answer(rows), (32704, 64, m))
            self.observe(grid, rows, (0, 1))
        for pad in (False, True):
            grid = Calendar(16, 64, pad)
            a, b = pins.switch(grid)
            self.assertEqual(pins.marginals(grid, a), pins.marginals(grid, b))
            self.assertEqual(grid.answer((a,)), (16, 16, 16))
            self.assertEqual(grid.answer((b,)), (16, 1, 1))
        for stops in ((-1, 0), (4, 3), (4, 8), (100, 68)):
            with self.assertRaises(RuntimeError):
                grid.read(*stops)

    def test_alias(self):
        grid = Calendar(2, 1)
        rows = ("10", "10")
        self.assertEqual(grid.answer(rows), (1, 0, 0))
        late = predict(rows, (0, 2), grid.rates, grid.credits, 8)
        self.assertEqual(late.relative, (0, 0))
        self.assertEqual(grid.read(*late.relative), (0, 0, 0))
