import sys
import unittest
from itertools import product
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective.subscription_trials import calls, dispatch, listeners, options
from collective.subscriptions import SPACE, Roster, bit, boundary, centers, groups, layer_prices, neighbors, willing


class Subscriptions(unittest.TestCase):
    def test_packing(self):
        words = [x for h in centers() for x in (h, *neighbors(h))]
        self.assertEqual(len(words), len(set(words)))
        self.assertEqual(set(words), set(SPACE.layer()))
        for g in (0, 5, 24, 45):
            r = groups(g)
            self.assertEqual((8*len(r.entries)+len(r.grants), r.price), (3240, 25))

    def test_ordinary_and_call(self):
        r = groups(5)
        self.assertEqual(len(r.grants), 40)
        for low in (0, 11, 19):
            a = r.grants[low:low+11:2]
            consent = tuple(i in a for i in range(len(r.entries)))
            self.assertEqual(listeners(r, (1,)*5, consent), a)
            for i in a:
                self.assertEqual(listeners(r, r.call(i), consent), (i,))

    def test_one_hole(self):
        r = groups(1)
        y = next(centers())
        off, on = options(r)
        for i in r.grants:
            self.assertEqual(sum(a != b for a, b in zip(r.tune(i, True), r.tune(i, False),
                                                        strict=True)), 1)
        self.assertEqual(listeners(r, tuple(map(bit, y)), off), ())
        self.assertEqual(listeners(r, tuple(map(bit, y)), on), r.grants)

    def test_small_boundaries(self):
        widths = (1, 2, 3)
        for sizes in product(range(2), range(3), range(4)):
            r, word = willing(widths, sizes)
            self.assertEqual(len(r.entries), boundary(widths, sizes))
            off, on = options(r)
            self.assertEqual(listeners(r, word, off), ())
            self.assertEqual(listeners(r, word, on), tuple(range(len(r.entries))))
            calls(r)

    def test_mixed_layer_collision(self):
        widths = (1, 2, 3)
        r = Roster(widths, (((0, 2, 1), (0, 1, 1)), ((0, 2, 2), (0, 1, 2)),
                            ((0, 0, 3), (0, 0, 1))))
        self.assertEqual(listeners(r, r.call(0), options(r)[1]), (0, 2))
        fixed, _ = willing(widths, (0, 1, 2))
        self.assertEqual(len(fixed.entries), 3)
        calls(fixed)
        layers, upper = layer_prices(SPACE.widths, (1, 1, 2, 2, 2))
        self.assertEqual((max(layers), upper), (116, 119))

    def test_changed_mind(self):
        a, b = (dispatch(j).direct() for j in (False, True))
        self.assertEqual((a["decision"], b["decision"]), (0, 1))
        self.assertTrue(all(i != j for i, j in zip(a["hired"], b["hired"], strict=True)))
        a, b = (dispatch(j, direct=True).direct() for j in (False, True))
        self.assertEqual(a, b)

    def test_reject(self):
        for y in ((0, 1), (1, 1), (2, 2), (3, 1), (2,), (1, True)):
            with self.assertRaises(RuntimeError):
                Roster((2, 2), (((1, 1), y),))
        with self.assertRaises(RuntimeError):
            groups(46)
        with self.assertRaises(RuntimeError):
            groups(0).tune(0, True)


if __name__ == "__main__":
    unittest.main()
