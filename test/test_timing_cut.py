"""A marked cut identifies selected paths, including hidden bypasses."""
import itertools
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_cut as cut

# One early edge crosses into a descendant before that descendant is
# discovered. Deciding whether to mark as we first see it would miss it.
EDGES = [(1, 3), (1, 5), (2, 4), (2, 7), (3, 5), (4, 5), (4, 6), (5, 6)]


def graph(edges=EDGES):
    return ("graph\t2\t8\t20\t1\n" + "".join(f"a\t{a}\t{b}\t1\t4\n" for a, b in edges)
            + "l\t1\tx\t0\t0\nl\t2\ty\t0\t0\n"
            + "e\t6\tz\t0\t0\t1\t1\ne\t7\tw\t0\t0\t1\t1\n")


def sample():
    return [f"{rate}\t{corner}\t{src}\t{dst}\t4\t-5\t10\t-14"
            for rate in cut.RATES for corner in cut.tc.CORNERS for src, dst in cut.tb.COUNTS]


class Cut(unittest.TestCase):
    def test_every_bypass_marked_exactly_once(self):
        raw = graph()
        new, count = cut.probe(raw, [(1, 3)], 20)
        self.assertEqual(count, 4)
        for a, b in EDGES:
            low, high = (21, 24) if (a, b) in ((1, 5), (2, 7), (4, 5), (4, 6)) else (1, 4)
            self.assertIn(f"a\t{a}\t{b}\t{low}\t{high}\n", new)
        self.assertEqual(new.split("l\t1")[1], raw.split("l\t1")[1])
        self.assertEqual(cut.probe(raw, [(1, 3), (2, 4)], 20)[1], 2)

    def test_bad_order_repeated_edges_and_two_hits_rejected(self):
        a, b = (1, 3), (3, 5)
        for raw, choice in ((graph(), []), (graph(), [a, a]), (graph(), [a, b]),
                            (graph(), [(2, 3)]), (graph([a, *EDGES]), [a]),
                            (graph([*EDGES, (6, 7)]), [a]), (graph(EDGES[::-1]), [a]),
                            (graph().replace("l\t2", "l\t5"), [a])):
            with self.assertRaises(ValueError):
                cut.probe(raw, choice, 1)
        with self.assertRaises(ValueError):
            cut.probe(graph(), [a], 0)

    def test_forecast_and_guards_against_all_small_path_pairs(self):
        scale = cut.MARK
        for x, y, a, b, e, l in itertools.product((0, scale // 2, scale), repeat=6):
            row = min(x, a), min(y, b), min(x, a + scale), min(y, b - scale)
            self.assertEqual(cut.room(row, 7, e, l), (min(x-e, a)-7, min(y+l, b)-7))
        for amount in (-1, scale + 1):
            with self.assertRaises(ValueError):
                cut.room(row, 0, 0, amount)

    def test_earlier_bank_fails_even_at_the_upper_setup_gain(self):
        groups = cut.sections(cut.benchmark("return"))
        fast = cut.bounds(groups[6, False])
        slow = cut.bounds(groups[6, True])
        self.assertEqual(fast[0], -1222826620)
        self.assertEqual(slow[1], -4858231214)
        self.assertLess(cut.room(fast, 0, 0, cut.MARK)[0], 0)
        self.assertEqual(cut.room(slow, 0, 0, 4858231213)[1], -1)
        self.assertEqual(cut.room(slow, 0, 0, 4858231214)[1], 0)

    def test_second_bank_admits_two_cell_trial_with_sharp_limits(self):
        groups = cut.sections(cut.benchmark("aperture"))
        early, late = 200 * cut.tb.PS, 120 * cut.tb.PS
        for (rate, slow), rows in groups.items():
            guard = cut.RATES[rate] * cut.tb.PS
            h, s = cut.room(cut.bounds(rows), guard, early, late if slow else 0)
            self.assertGreaterEqual(min(h, s), 0)
        fast = cut.bounds(groups[5, False])
        slow = cut.bounds(groups[6, True])
        self.assertEqual(cut.room(fast, 25 * cut.tb.PS, 52264917120, 0)[0], 0)
        self.assertEqual(cut.room(fast, 25 * cut.tb.PS, 52264917121, 0)[0], -1)
        self.assertEqual(cut.room(slow, 0, early, 9151041919)[1], -1)
        self.assertEqual(cut.room(slow, 0, early, 9151041920)[1], 0)
        self.assertEqual(cut.room(slow, 0, early, late)[1], 2848958080)

    def test_table_shape_shift_and_guard(self):
        rows = sample()
        groups = cut.sections("\n".join(rows))
        self.assertEqual([len(group) for group in groups.values()], [84, 42, 84, 42])
        for bad in (rows[1:], rows + rows, [rows[0].replace("10", "3"), *rows[1:]],
                    [rows[0].replace("-14", "-2"), *rows[1:]]):
            with self.assertRaises(ValueError):
                cut.parse("\n".join(bad))

    def test_both_zero_minima_and_early_host(self):
        corner = cut.tc.CORNERS[0]
        paths = {cut.tc.PVT[0]: {p: {"ps": [100] * 6} for p in ("clk", "rst_n")}}
        adjusted = cut.adjust(paths, corner, ("rst_n", "port"))
        self.assertEqual(adjusted, (-8122 * cut.tb.PS, 0))
        self.assertEqual(cut.adjust(paths, corner, ("ena", "port")), (-8000 * cut.tb.PS, 0))
        self.assertEqual(cut.adjust(paths, corner, ("internal", "register")), (0, 0))
        paths[cut.tc.PVT[0]]["rst_n"]["ps"][5] = 4000
        with self.assertRaises(ValueError):
            cut.adjust(paths, corner, ("rst_n", "port"))
