"""The first four inputs can pay arbitrary integer fees on every row."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import five, register as r
from collective.charges import Effect, IDENTITY as ID, ZERO, measure


# One request table with all four ranks and both signs of charge.
TABLE = (
    r.Row((4, 2, 3, 1), (1, 0, -1, 2), (0, -1, 1, 0)),
    r.Row((1, 4, 4, 0), (0, -1, 1, 0), (2, 0, -1, 0)),
    r.Row((3, 2, 2, 2), (0, 1, 0, 1), (-1, 0, 0, -1)),
    r.Row((4, 4, 4, 4), (-1, 1, 0, 0), (1, 1, 1, 0)),
)


class Register(unittest.TestCase):
    def test_all_maps_at_every_feasible_depth(self):
        for f in product(ID, repeat=4):
            row = r.Row(f)
            for depth in range(4):
                if depth < row.loss:
                    with self.assertRaisesRegex(RuntimeError, "merge count"):
                        r.split(row, depth)
                    continue
                layers = r.split(row, depth)
                self.assertEqual(len(layers), depth+1)
                self.assertTrue(all(tuple(sorted(p)) == ID for p in layers))
                for i, out in enumerate(f):
                    j = layers[0][i]
                    for p in layers[1:]:
                        j = p[r.MERGE[j]]
                    self.assertEqual(j, out)

    def test_agreement_with_ticks(self):
        program = r.four(TABLE)
        self.assertLessEqual(len(program.columns), 3_000_000)
        self.assertEqual(program.merges, 3)
        for x, want in enumerate(TABLE):
            got = measure(program.word(x))
            self.assertEqual(got.f[:4], want.f)
            self.assertEqual(got.c[:4], tuple(program.c+i for i in want.c))
            self.assertEqual(got.e[:4], tuple(program.e+i for i in want.e))

    def test_one_actual_input_gets_the_price(self):
        # A when item zero is present, B when item one is present.
        source = r.Program(3, tuple("01ab+".index(a)-1 for a in five.PAIRS))
        goal = tuple(Effect(ID, ZERO, (0, 0, 0, int(x == 3), 0)) for x in range(4))
        result = r.from_totals(goal, source)
        self.assertLessEqual(len(result.columns), 3_000_000)
        self.assertEqual(result.merges, 0)
        for x, want in enumerate(goal):
            self.assertEqual(result.effect(x), want)
        for x, y in product(range(4), repeat=2):
            joint = int(result.word(x), 2) & int(result.word(y), 2)
            self.assertEqual(joint, int(result.word(x | y), 2))

    def test_controls(self):
        with self.assertRaisesRegex(RuntimeError, "four integers"):
            r.Row((0, 1, 2, 3), (0, 0, 0))
        with self.assertRaisesRegex(RuntimeError, "four integers"):
            r.Row(ID)
        with self.assertRaisesRegex(RuntimeError, "per subset"):
            r.four(TABLE[:3])
        with self.assertRaisesRegex(RuntimeError, "Unknown item"):
            r.Program(1).word(2)
        with self.assertRaisesRegex(RuntimeError, "Unequal E"):
            r.equal_totals((Effect(ID), Effect(ID, ZERO, (0, 1, 0, 0, 0))))
        with self.assertRaisesRegex(RuntimeError, "reversible"):
            r.equal_totals((Effect(r.MERGE),))
        # Swapping branch order cannot increase E on a release.
        with self.assertRaisesRegex(RuntimeError, "increase total E"):
            r._select(1, 1, Effect(ID), Effect(ID, ZERO, (1, 0, 0, 0, 0)))

    def test_composition_uses_the_output_as_index(self):
        a = Effect((1, 2, 3, 4, 0), (1, 0, 1, 0, 1), ZERO)
        b = Effect((2, 0, 1, 3, 4), ZERO, (-1, 0, 1, 0, 2))
        self.assertEqual(a.then(r.after(a, b)), b)
        q = r.equal_totals((a,)).then(r.equal_totals((b,)))
        self.assertEqual(q.effect(0), a.then(b))


if __name__ == "__main__":
    unittest.main()
