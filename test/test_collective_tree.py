import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.team_tree import Formula, Line, Tree, ambiguous, rosters


def check_role(j):
    return Line(0, 3 << (2*j), True)


def two():
    x, y = (tuple(check_role(i+j) for i in range(2)) for j in (0, 2))
    return Tree((x, y, y), (False, True, True, False))


def five():
    # The first test spans two plans. Both hit and miss subtrees fit four slots.
    one = Line(0, 0, False)
    a, b, c, d, e, f, g, h, i, j = map(check_role, range(10))
    questions = [(a, f)]
    for depth in range(1, 5):
        for path in product((False, True), repeat=depth):
            if path[0]:
                test = [(b, c), (d, e), (g, h), (i, j)][depth-1]
            elif depth == 1:
                test = (a, one)
            elif path[1]:
                test = [(b, c), (d, e), (one, one)][depth-2]
            else:
                test = [(f, one), (g, h), (i, j)][depth-2]
            questions.append(test)
    leaves = []
    for first, x, y, z, w in product((False, True), repeat=5):
        leaves.append((x and y) != (z and w) if first else y and z and w)
    return Tree(tuple(questions), tuple(leaves))


def assign(tree, cases, bits):
    """Independent extension of a fixed tree into the Tseitin variables."""
    for pair in tree.questions:
        for line in pair:
            for i in range(bits):
                yield bool(line.ones & (1 << i))
                yield bool(line.zeros & (1 << i))
            yield line.invert
    yield from tree.leaves
    for word in cases:
        for pair in tree.questions:
            for line in pair:
                yield line.holds(word) == line.invert
                yield line.holds(word)
            yield all(line.holds(word) for line in pair)


class TreeExamples(unittest.TestCase):
    def test_shape(self):
        self.assertEqual([len(rosters(3, i)) for i in (1, 2, 3)], [400, 676, 729])
        self.assertEqual(len(set(rosters(3, 3))), 729)
        missed = ambiguous(rosters(3, 1), 3)
        self.assertEqual(len(missed), 144)
        self.assertTrue(all(not (check_role(0).holds(w) and check_role(3).holds(w)) for w in missed))
        with self.assertRaises(RuntimeError):
            Formula(5, 5, range(1 << 20))

    def test_sense(self):
        for ones, zeros, inverted in product(range(4), range(4), (False, True)):
            line = Line(ones, zeros, inverted)
            for word in range(4):
                ok = all(not ones >> i & 1 or word >> i & 1 for i in (0, 1))
                ok &= not bool(word & zeros)
                self.assertEqual(line.holds(word), bool(ok) ^ inverted)

    def test_controls(self):
        for tree, q, words in ((two(), 2, range(256)),
                               (five(), 5, [sum(v << (2*i) for i, v in enumerate(row))
                                            for row in product((0, 3), repeat=10)])):
            self.assertEqual(tree.failures(q, words), [])
            check = words if q == 2 else words[::13]
            formula = Formula(q, q, check)
            model = list(assign(tree, check, 4*q))
            self.assertEqual(len(model), formula.n)
            values = {i if b else -i for i, b in enumerate(model, 1)}
            self.assertTrue(all(any(lit in values for lit in clause) for clause in formula.clauses))
            self.assertEqual(formula.decode(values), tree)
            # Flip the used leaf for the all-empty roster.
            leaf = formula.leaves[0]
            values.remove(-leaf)
            values.add(leaf)
            self.assertFalse(all(any(lit in values for lit in c) for c in formula.clauses))


if __name__ == "__main__":
    unittest.main()
