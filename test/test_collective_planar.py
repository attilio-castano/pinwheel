"""Physical masks, rank obstructions, and certificates for shared decisions."""
from collections import Counter
from dataclasses import replace
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import holds, planar, planar_search as search
from collective import planar_probes as pr, planar_probe_search as sweep
from collective.cut_network import Slot
from collective.front_search import profiles


class PlanarTest(unittest.TestCase):
    def test_extremes_do_not_suffice(self):
        p = planar.Problem(5, (2, 3, 4), (2, 4, 5), (2, 2, 2), ("?1?1?", "?1010", "?1?1?"))
        ends = search.images(p.k, p.src, p.rows)
        self.assertEqual(sum(row.count("?") for row in p.rows), 7)
        self.assertIn(p.dst, ends)
        self.assertIn((5, 5, 5), ends)
        self.assertIn((4, 4, 5), ends)
        self.assertIn((2, 5, 5), ends)
        self.assertNotIn((4, 5, 5), ends)
        self.assertEqual(p.obstruction(), ((0, 1), (1, 2)))
        with self.assertRaisesRegex(RuntimeError, "No disjoint routing"):
            p.compile()

        fixed = replace(p, rows=("01?11", "01?10", "0101?"))
        self.assertIsNone(fixed.obstruction())
        code = fixed.compile()
        self.assertEqual(code.slots, (Slot(0, 2, 0, 1), Slot(1, 2, 0, 0), Slot(2, 4, 1, 1)))
        self.assertEqual(code.emit(fixed.cap), ({0}, {0, 4}, {0, 2}))
        catalog = tuple(profiles(3, 2))
        for f, g in product(catalog, repeat=2):
            word = tuple(map(frozenset.union, code.emit(f), code.emit(g)))
            h = tuple(map(min, f, g))
            self.assertEqual(word, code.emit(h))
            image = holds.replay(5, word)
            self.assertEqual(tuple(image[x] for x in p.src), tuple(p.dst[j] for j in h))
        self.assertEqual(search.brute(fixed, catalog, Counter()), 3)

    def test_wrap_can_move_the_first_path(self):
        p = planar.Problem(3, (0, 2), (1, 3), (0, 1), ("?01", "?00"))
        self.assertEqual(p.least(0, 0, (0, 0, 0)), (0, 0, 1))
        self.assertEqual(p.anchor(), ((0, 1, 1), (2, 3, 3)))
        self.assertEqual(p.compile().slots, ())
        lost = replace(p, rows=("001", "?00"))
        self.assertEqual(lost.obstruction(), ((0, 0), (1, 1)))
        with self.assertRaisesRegex(RuntimeError, "No separated identity"):
            lost.compile()

    def test_disconnected_shift(self):
        cap = (2, 2, 4, 4, 4)
        self.assertEqual(tuple(planar.runs(cap)),
                         (((0, 1), (1, 2), (2, 3), (3, 4)), ((0, 2),), ((2, 4),)))
        p = planar.Problem(5, tuple(range(5)), tuple(range(5)), cap, ("?????",)*4)
        stats = Counter()
        search.check(p, profiles(5, 4), stats, exhaustive=True)
        self.assertEqual(stats["programs"], 1)
        self.assertEqual(stats["variable"], 6)
        with self.assertRaisesRegex(RuntimeError, "outside"):
            p.compile().emit((3, 3, 4, 4, 4))

    def test_reject_inconsistent_paths(self):
        p = planar.Problem(3, (0, 1, 2), (0, 1, 2), (2, 2, 2), ("???",)*3)
        paths = p.compile().paths
        # This is a legal path in isolation. It contradicts other visits.
        with self.assertRaisesRegex(RuntimeError, "Inconsistent"):
            planar.verify(p, paths | {(0, 1): (0, 1, 1, 1)})
        with self.assertRaisesRegex(RuntimeError, "Unavailable"):
            planar.verify(replace(p, rows=("1??", "???", "???")), paths)
        with self.assertRaisesRegex(RuntimeError, "endpoints"):
            planar.verify(p, paths | {(0, 0): (0, 0, 0, 1)})
        with self.assertRaisesRegex(RuntimeError, "domain"):
            planar.verify(p, {})

    def test_empty_and_invalid(self):
        p = planar.Problem(3, (-2, 0), (-2, 0), (0, 1), ())
        self.assertEqual(p.compile().emit(p.cap), ())
        self.assertEqual(replace(p, cap=(1, 1)).obstruction(), ((0, 1),))
        for change in [dict(k=2), dict(rows=("0?x",)), dict(rows=("??",)),
                       dict(src=(-2, 1)), dict(dst=(0, 0)), dict(cap=(1, 0))]:
            with self.assertRaises(RuntimeError):
                replace(p, **change)

    def test_small_masks_and_encoders(self):
        got = search.sweep(2, (0, 1), 2)
        self.assertEqual((got["masks"], got["families"], got["programs"], got["encoders"]),
                         (81, 126, 90, 1251))


class ProbeTest(unittest.TestCase):
    def test_minimum_list_and_isolation(self):
        cap = (2, 2, 4, 4, 4)
        tests = pr.shifts(cap)
        self.assertEqual(len(tests), 3)
        self.assertIsNone(pr.gap(cap, tests))
        for i, omitted in enumerate(tests):
            others = tests[:i]+tests[i+1:]
            gap = pr.gap(cap, others)
            self.assertIsNotNone(gap)
            self.assertTrue(pr.covers(omitted, gap))
            for even in (False, True):
                p = pr.isolate(cap, gap, even=even)
                if even:
                    self.assertEqual((p.k, p.n), (9, 10))
                    self.assertTrue(all(set(row[1::2]) == {"1"} for row in p.rows))
                states = search.images(p.k, p.src, p.rows)
                for f in sweep.menu(cap):
                    self.assertEqual(sweep.image(p, f) in states, not pr.covers(f, gap))
        with self.assertRaisesRegex(RuntimeError, "maximal"):
            pr.isolate(cap, ((0, 1),))

    def test_other_sufficient_list(self):
        cap = (1, 1, 4, 4, 4)
        start = tuple(range(5))
        tests = (start, (0, 1, 3, 4, 4), cap)
        self.assertNotEqual(tests, pr.shifts(cap))
        self.assertIsNone(pr.gap(cap, tests))
        p = planar.Problem(5, start, start, cap, ("?????",)*3)
        states = sweep.library(p)
        code = pr.learn(p, ((f, states[f]) for f in tests))
        for f in sweep.menu(cap):
            self.assertEqual(holds.replay(5, code.emit(f)), f)
        self.assertEqual(len(code.slots), 4)
        self.assertGreater(sum(d.count("?") for d in code.problem.rows), len(code.slots))

    def test_invalid_demonstrations(self):
        p = planar.Problem(3, (0, 1, 2), (1, 2, 3), (2, 2, 2), ("???",)*3)
        states = sweep.library(p)
        demos = [(f, states[sweep.image(p, f)]) for f in pr.shifts(p.cap)]
        self.assertEqual(len(pr.learn(p, demos).slots), 3)
        with self.assertRaisesRegex(RuntimeError, "untested"):
            pr.learn(p, demos[1:])
        with self.assertRaisesRegex(RuntimeError, "duration"):
            pr.learn(p, [(p.src, ())])
        with self.assertRaisesRegex(RuntimeError, "holds"):
            pr.learn(p, [(p.src, ({3},)*3)])
        with self.assertRaisesRegex(RuntimeError, "wrong answer"):
            pr.learn(p, [(p.src, demos[-1][1])])
        with self.assertRaisesRegex(RuntimeError, "fixed site"):
            pr.learn(replace(p, rows=("000",)*3), demos)

    def test_small_diagnostic_oracle(self):
        self.assertEqual(sweep.black_box(2)["sufficient"], 2)
        self.assertEqual(sweep.certificates(3)["excluded"], 10)


if __name__ == "__main__":
    unittest.main()
