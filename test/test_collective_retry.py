"""The proposed retry changes only the last low edge of one guard."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import retry as r
from collective.retry_bounds import shortest
from collective.retry_routes import Routes, actions, relative


class Retry(unittest.TestCase):
    def test_whole_frame(self):
        for k in range(3, 259):
            for b in (False, True):
                for q in range(k+1):
                    self.assertEqual(r.move(k, q, b), r.raw(k, q, str(int(b))))

    def test_single(self):
        for balanced in (False, True):
            book = r.single(balanced)
            self.assertEqual(set(book), set(r.ALL))
            self.assertEqual({len(w) for w in book.values()}, {40 if balanced else 23})

    def test_cost_of_reversal(self):
        self.assertEqual(shortest(40)["single"], [(40, 32)])

    def test_actions(self):
        for k in range(3, 10):
            for t in range(2*k):
                for a in actions(k):
                    w = a.words(k, t)
                    self.assertEqual(relative(k, t, w.low), a.left)
                    self.assertEqual(relative(k, t, w.high), a.right)

    def test_pair_coverage(self):
        for k, width in ((3, 21), (4, 40)):
            book = Routes(k).build()
            self.assertEqual(book.width, width)
            book.check()
            self.assertEqual(len(book.time), k**(2*k))
            if k == 3:
                for f, g in product(book.maps, repeat=2):
                    book.lookup(f, g)
            book.parent[0] = 0
            with self.assertRaisesRegex(RuntimeError, "Invalid route"):
                book.check()

    def test_selection(self):
        book = Routes(4).build()
        f, g = (3, 2, 1, 0), (0, 1, 3, 2)
        w = book.lookup(f, g)
        for answers in product((0, 1), repeat=4):
            tx = [w.send(x) for x in answers]
            bus = "".join(map(min, zip(*tx, strict=True)))
            image = [r.raw(4, i, r.invert(bus)) for i in range(4)]
            self.assertEqual(image, [(x, 30) for x in (f if all(answers) else g)])
        for retry in (0, 1):
            self.assertNotEqual(tuple(r.raw(4, i, w.low, retry)[0] for i in range(4)), f)


if __name__ == "__main__":
    unittest.main()
