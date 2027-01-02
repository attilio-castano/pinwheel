import sys
import unittest
from itertools import product
from random import Random
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.duplex_raw import simulate
from collective.flow import Holds
from collective.flow_questions import Book, Tree, directory


def minimum(tree):
    # Try every nonempty subset of owners at every leaf, independent of the allocator.
    best = tree.leaves * tree.owners
    for row in product(range(1, 1 << tree.owners), repeat=tree.leaves):
        cost = sum(w.bit_count() for w in row)
        if cost >= best:
            continue
        heap = [0]*(tree.leaves-1)+list(row)
        for j in range(tree.leaves-2, -1, -1):
            heap[j] = heap[2*j+1] | heap[2*j+2]
        if all(not (s & ~w) for s, w in zip(tree.sources, heap)):
            best = cost
    return best


class Questions(unittest.TestCase):
    def test_small_books(self):
        for sources in product(range(4), repeat=3):
            tree = Tree(2, sources)
            compact, full = tree.book(), tree.full()
            self.assertEqual(compact.sites, minimum(tree))
            for answers in product(range(8), repeat=2):
                leaf = tree.path(answers)
                for b in (compact, full):
                    labels = (answers[0]+answers[1]) % 16
                    r = b.resolve(answers, labels).report()
                    self.assertEqual(r.finish, Holds(((1 << b.sites)-1) ^ b.members(leaf)))
                    self.assertEqual(r.count, labels >> leaf & 1)
                    self.assertEqual(r.votes[:4:2], (leaf >> 1, leaf & 1))
                    self.assertEqual(r.votes[1:4:2], (1-(leaf >> 1), 1-(leaf & 1)))

    def test_minimum(self):
        rng = Random(81442)
        for _ in range(25):
            tree = Tree(2, tuple(rng.randrange(4) for _ in range(7)))
            self.assertEqual(tree.book().sites, minimum(tree))
        self.assertEqual(Tree(1, (1,)*7).full().sites, 8)
        self.assertEqual(Tree(3, (7,)*7).book().sites, 12)

    def test_directory(self):
        b = directory(6)
        self.assertEqual(b.sites, 64)
        self.assertEqual(b.tree.book().sites, 64)
        self.assertEqual(b.tree.full().sites, 2048)
        # A nontarget sibling can cast the deciding vote and immediately leave.
        for leaf in range(64):
            answers = [0]*64
            j = 0
            for k in reversed(range(6)):
                if leaf >> k & 1:
                    answers[leaf ^ (1 << k)] |= 1 << j
                j = 2*j+1+(leaf >> k & 1)
            self.assertEqual(b.tree.path(answers), leaf)
            labels = 0xAC6520FD837CA514
            p = b.resolve(answers, labels)
            t = p.split("01")
            r = p.check(t, simulate(t), "01")
            self.assertEqual(r.count, labels >> leaf & 1)
            self.assertEqual(r.finish, Holds((1 << 64)-1 ^ (1 << leaf)))

    def test_rejections(self):
        tree = Tree(2, (3,))
        for f in (lambda: Tree(0, ()), lambda: Tree(1, (1, 1)), lambda: Tree(2, (4,)),
                  lambda: tree.path((1,)), lambda: Book(tree, ((0, 0), (1, 0))),
                  lambda: Book(tree, ((0, 1), (0, 0))), lambda: tree.book().resolve((1, 0), 4)):
            with self.assertRaises(RuntimeError):
                f()


if __name__ == "__main__":
    unittest.main()
