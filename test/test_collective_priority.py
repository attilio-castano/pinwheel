import sys
import unittest
from dataclasses import replace
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.inhibition import live, resolve
from collective.inhibition_raw import simulate
from collective.priority import MAX_WIDTH, Book


@lru_cache(maxsize=None)
def minimax(widths):
    """Independent enumeration of ordered binary root splits."""
    if len(widths) == 1:
        return widths[0]
    return 1 + min(max(minimax(widths[:k]), minimax(widths[k:]))
                   for k in range(1, len(widths)))


class Priority(unittest.TestCase):
    def test_optimum(self):
        for n in range(1, 8):
            for widths in product(range(4), repeat=n):
                book = Book(widths)
                self.assertEqual(book.width, minimax(widths))
                self.assertLessEqual(book.width, replace(book, separate=True).width)
        self.assertEqual(Book((0, 1, 0)).end, 5)
        self.assertEqual(Book((0,)*15+(4,)).end, 32)

    def test_all_subsets(self):
        for widths in ((0, 1, 0), (2, 0, 1), (1, 1, 1), (0, 2, 0, 1)):
            entries = [(i, x) for i, n in enumerate(widths) for x in range(1 << n)]
            for separate in (True, False):
                book = Book(widths, separate)
                for k in range(1, len(entries)+1):
                    for selected in combinations(entries, k):
                        book.guard(selected)

    def test_tied(self):
        # Every pair of four-bit payloads. Older losers can change renewal phases.
        book = Book((0,)*15+(4,))
        first = None
        for x, y in product(range(16), repeat=2):
            case = ((0, 0), (15, x), (5, 0), (15, y), (14, 0))
            tape, row = book.guard(case)
            if first is None:
                first = row.dates
            self.assertEqual(row.dates, first)
            self.assertEqual(tape.replies, tuple(map(int, f"{16+(x|y):05b}")))

    def test_naive(self):
        book = Book((0,)*15+(4,))
        rows = ((15, 5), (15, 10), (7, 0))
        a, _ = book.guard(rows)
        b = book.tape(rows, compare_fields=True)
        simulate(b)
        self.assertEqual((a.replies, b.replies), ((1, 1, 1, 1, 1), (1, 1, 0, 1, 0)))
        self.assertEqual([live(resolve(t)[0][-2].phase) for t in (a, b)], [3, 2])

    def test_holes(self):
        book = Book((0, 1, 0))
        for x in (-1, 1, 5, 6, 7, 8, True):
            with self.assertRaises(RuntimeError):
                book.decode(x)
        for entry in ((-1, 0), (0, -1), (1, 2), (3, 0), (True, 0)):
            with self.assertRaises(RuntimeError):
                book.sender(*entry)
        self.assertEqual(Book((0,)).decode(0), (0, 0))
        with self.assertRaises(RuntimeError):
            Book((0,)).tape(((0, 0),))
        for widths in ((), (True,), (-1, 0), (MAX_WIDTH+1,), (MAX_WIDTH, 0)):
            with self.assertRaises(RuntimeError):
                Book(widths)
