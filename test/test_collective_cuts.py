"""Placement by sorting under a changing checkpoint mask."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import catalan, catalan_search, cut_network, cut_search, holds
from collective import cut_audit, cut_count, cut_margin


class MaskedLayouts(unittest.TestCase):
    def test_survey(self):
        self.assertEqual(cut_search.survey(3, 6),
                         dict(k=3, dates=6, layouts=4096, complete=3519, programs=17595))
        self.assertEqual(cut_search.periodic(5), 155)

    def test_missing(self):
        rows = [{0, 2, 4}]*4
        net = cut_network.analyze(5, 2, rows)
        self.assertIsNotNone(net.missing)
        impossible = tuple(max(0, i-net.missing) for i in range(5))
        self.assertNotIn(impossible, cut_search.reachable(5, 2, rows))
        with self.assertRaisesRegex(RuntimeError, "shift"):
            net.emit((0, 0, 1, 1, 2))
        with self.assertRaisesRegex(RuntimeError, "checkpoint"):
            cut_network.analyze(5, 2, [{-1, 1}])

    def test_move_and_merge(self):
        k, b = 5, -8
        # All levels available, but a different phase disabled on alternate dates.
        rows = [set(range(k)) - ({0} if t % 2 else {4}) for t in range(7)]
        net = cut_network.analyze(k, b, rows)
        self.assertIsNone(net.missing)
        programs = {f: net.emit(f) for f in catalan_search.rules(k)}
        for a, d in product(programs, repeat=2):
            resolved = tuple(x | y for x, y in zip(programs[a], programs[d], strict=True))
            expected = catalan.meet((a, d))
            self.assertEqual(resolved, programs[expected])
            end = holds.replay(k, resolved)
            self.assertEqual(tuple(holds.value(end, b+i)-b-len(rows) for i in range(k)), expected)


class MissingSlots(unittest.TestCase):
    def test_count(self):
        self.assertEqual(cut_audit.count(5), dict(k=5, complete=729, minimal=64))
        for odds in ((0, 3, 1, 0), (1, 1, 1, 1, 1, 1), (4, 0, 3, 2, 0, 2)):
            self.assertEqual(cut_count.full(4, odds), cut_count.transfer(
                4, cut_count.passes(4, len(odds)), odds))
        path = cut_margin.calendar(5, 0, 4)
        self.assertEqual(cut_count.transfer(5, path, (2, 1, 1, 1)), 4)
        self.assertEqual(cut_count.transfer(5, path, (1, 1, 1, 2)), 8)

    def test_repair(self):
        self.assertEqual(cut_audit.repairs(5, 4), 50)
        cut_audit.irregular(1776, 50)
        with self.assertRaisesRegex(RuntimeError, "Non-alternating"):
            cut_margin.reserve(3, [cut_margin.Slot(0, 1, 1)]*2)
        for k in (3, 5, 11, 31):
            for r in (1, 2, 7, 32):
                path = cut_margin.diagonals(k, r)
                self.assertEqual(cut_margin.reserve(k, path), r)
                self.assertEqual(len(path), (k-1)*(k+2*r)//2)

    def test_polygon(self):
        self.assertEqual(cut_audit.polygon(3, 1, True)["rejected"], 21)
        self.assertEqual(cut_audit.polygon(5, 1, False)["rejected"], 35)
        self.assertEqual(cut_audit.polygon(5, 2, False)["rejected"], 84)


if __name__ == "__main__":
    unittest.main()
