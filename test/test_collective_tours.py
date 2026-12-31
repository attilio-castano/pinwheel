"""One-shot recovery of an aggregate premium by a tour of the five phases."""
import contextlib
from dataclasses import replace
from io import StringIO
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import five_sweep as sweep, tour_search, tours
from collective.five import PAIRS, ROOT


class TourTests(unittest.TestCase):
    def test_ticks_and_composition(self):
        for t in (tours.OPEN, tours.BALANCED):
            t.check()
            for x, y in product(range(4), repeat=2):
                self.assertEqual(int(t.send(x), 2) & int(t.send(y), 2), int(t.send(x | y), 2))
            with self.assertRaisesRegex(RuntimeError, "totals"):
                replace(t, e=t.e+1).check()
        with self.assertRaisesRegex(RuntimeError, "cycle"):
            replace(tours.OPEN, pattern=PAIRS).check()
        with self.assertRaisesRegex(RuntimeError, "bitmap"):
            tours.OPEN.send(4)

    def test_cheaper_tour(self):
        with contextlib.redirect_stdout(StringIO()):
            self.assertEqual(tour_search.minimum(False), tours.OPEN)

    def test_repair_template(self):
        words = list(sweep.shortest_cores())
        self.assertEqual(len(words), 10)
        self.assertIn(PAIRS, words)
        table, _ = sweep.corrections(64)
        self.assertNotIn((5, 0), table)
        with contextlib.redirect_stdout(StringIO()):
            baseline = sweep.search()
        self.assertEqual(sweep.audit(baseline), (1775, 1034, 568))

    def test_lift_needs_more_than_signs(self):
        self.assertTrue(sweep.tour((1, 2, 3, 4, 0)))
        self.assertFalse(sweep.tour(ROOT))
        self.assertEqual(sweep.parity(ROOT), sweep.parity((1, 2, 3, 4, 0)))
        for word in (PAIRS, tours.OPEN.pattern, tours.BALANCED.pattern):
            graph = sweep.live_graph()
            for row, actual in enumerate(sweep.effects(word)):
                panel = c = e = parity = 0
                for bit in sweep.expand(word, row):
                    panel, x, y, flip = graph[panel][int(bit)]
                    c, e, parity = c+x, e+y, parity ^ flip
                self.assertEqual((panel, c, e, parity),
                                 (0, sum(actual.c), sum(actual.e), sweep.parity(actual.f)))


if __name__ == "__main__":
    unittest.main()
