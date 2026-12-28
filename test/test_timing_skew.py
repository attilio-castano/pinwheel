"""Signed launch/capture changes on the guarded clock leaves."""
from itertools import product
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_skew as skew


class Skew(unittest.TestCase):
    def setUp(self):
        edge = skew.Edge
        self.costs = {
            edge(1, 2, True, "macro"): -2741, edge(2, 3, True, "macro"): 2880,
            edge(3, 1, False, "macro"): 5006, edge(3, 1, True, "macro"): 16009,
            edge(4, 0, True, "macro"): -60434, edge(0, 4, True, "macro"): 511855,
            edge(0, 4, True, "row"): 3805, edge(0, 4, True, "all"): -139195,
        }

    def test_cycle_excludes_every_signed_phase_not_only_delays(self):
        for uniform, step, best in ((False, 1, 2572), (True, 1, 1715), (False, 5000, 2259)):
            self.assertEqual(skew.optimum(5, self.costs, uniform, step), best)
            okay = skew.weighted(self.costs, best, uniform, step)
            self.assertFalse(skew.cycle(5, okay))
            loop = skew.cycle(5, skew.weighted(self.costs, best + 1, uniform, step))
            self.assertEqual(len(loop), 3)
            self.assertLess(sum(w for _, w in loop), 0)
        with self.assertRaises(ValueError):
            skew.optimum(5, self.costs, False, 10000)

    def test_early_cycle_matches_exhaustive_signed_feasibility(self):
        # Three vertices with one disconnected or negative component allowed.
        pairs = ((0, 1), (1, 0), (2, 1), (1, 2), (0, 2), (2, 0))
        for rooms in product((None, -1, 1), repeat=len(pairs)):
            edges = [(skew.Edge(a, b, False, "macro"), w)
                     for (a, b), w in zip(pairs, rooms, strict=True) if w is not None]
            # A feasible shortest-path assignment uses at most two unit arcs.
            feasible = any(all(v[e.dst] - v[e.src] <= w for e, w in edges)
                           for v in product(range(-2, 1), repeat=3))
            for stable in (False, True):
                result = skew.cycle(3, edges, stable=stable)
                self.assertEqual(bool(result), not feasible)
                if result:
                    self.assertLess(sum(w for _, w in result), 0)
                    self.assertTrue(all(e.dst == f.src for (e, _), (f, _) in
                                        zip(result, result[1:] + result[:1], strict=True)))

    def test_offset_cannot_relax_the_aligned_macro(self):
        for scope, offset in (("row", 56629), ("all", 199629)):
            for shift in (-1, 0, 1000000):
                edges = skew.weighted(self.costs, 0, False, 1, scope, offset + shift)
                self.assertEqual(bool(skew.cycle(5, edges)), shift < 0)
                self.assertLessEqual(max(w for e, w in edges if e.src == 0), 511855)
        self.assertEqual(skew.floor_offsets(self.costs, [0, 2741, 0, 0, 60434], 0, False),
                         {"macro": 0, "row": 56629, "all": 199629})

    def test_integer_rounding_and_reversed_setup(self):
        clocks = {"x": 1, "y": 2}
        # Undo phases (0, 8, 3) fs before taking the integer floor.
        table = "internal\tregister\ty/D\t0\t499999\tx/Q\t-499999\tx/Q"
        edges = dict(skew.observations(table, clocks, [0, 8, 3], "fast", "mixed6", {}))
        self.assertEqual(skew.ticks(edges), {skew.Edge(1, 2, True, "macro"): -1,
                                             skew.Edge(2, 1, True, "macro"): 0})
        for step, raw, d in product((1, 3, 5000), (-1, 0, 487, 500023, -500024), (-2, 0, 1)):
            self.assertEqual(d <= (raw // skew.tg.FS) // step, step * d * skew.tg.FS <= raw)

    def test_terminal_only_and_complete_register_identity(self):
        graph = ("graph\t3\t8\t5000\t0\nc\t0\t1\t70\t80\nc\t1\t2\t1\t2\n"
                 "l\t1\ta/Q\t2\t0\ne\t5\ta/D\t0\t2\t0\t0\ne\t6\ta/D\t1\t2\t0\t0\n")
        def moved(g):
            return skew.apply(g, {"a": 1}, [0, 1])
        self.assertEqual(moved(graph), graph.replace("c\t1\t2\t1\t2", "c\t1\t2\t100001\t100002"))
        for bad in (graph + "c\t2\t3\t0\t1\n", graph.replace("a/Q", "b/Q"), graph.replace("a/D", "b/D"),
                    graph.replace("a/D\t1", "a/D\t0"), graph.replace("a/D\t1\t2", "a/D\t1\t1")):
            with self.assertRaises(ValueError):
                moved(bad)

    def test_independent_clock_error_costs_two_radii_on_internal_pairs(self):
        cycle = [skew.Edge(1, 2, True, "macro"), skew.Edge(2, 3, True, "macro"),
                 skew.Edge(3, 1, False, "macro")]
        steps = (1, 1000, 2000, 5000, 10000)
        self.assertEqual(skew.error_limits(self.costs, cycle, steps),
                         {1: 857, 1000: 629, 2000: 503, 5000: 3, 10000: -1})
        for malformed in (cycle[1:], [skew.Edge(1, 1, False, "macro")],
                          [skew.Edge(4, 0, True, "macro"), skew.Edge(0, 4, True, "macro")]):
            with self.assertRaises(ValueError):
                skew.error_limits(self.costs, malformed)

    def test_clock_cycle_on_guarded_layout(self):
        names, costs = skew.decode(skew.fixture("guard"))
        self.assertEqual(len(costs), 11587)
        def index(i):
            return names.index(f"clknet_leaf_{i}_clk")
        cycle = [skew.Edge(index(a), index(b), stress, "macro") for a, b, stress in
                 ((186, 185, True), (185, 187, True), (187, 186, False))]
        self.assertEqual([costs[e] for e in cycle], [-2741, 2880, 5006])
        self.assertEqual(skew.error_limits(costs, cycle), {1: 857, 1000: 629, 2000: 503, 5000: 3})
        self.assertEqual(costs[skew.Edge(0, index(592), True, "row")], 3805)
        self.assertEqual(costs[skew.Edge(index(592), 0, True, "macro")], -60434)

    def test_compact_input_binding(self):
        for name in skew.BENCHMARKS:
            root = skew.tc.ROOT / "test/fixtures/streaming-8x4-timing"
            source = (root / (name + "-leaves.tsv")).read_text()
            clocks, costs = skew.decode(source)
            self.assertEqual(skew.encode(clocks, costs), source)
            header, first, _ = source.split("\n", 2)
            for bad in (source + first + "\n", source.replace(header, "origin"),
                        source.replace(first, "1\t2\t1\tall\t0")):
                with self.assertRaises(ValueError):
                    skew.decode(bad)
