"""Negative controls for the board-independent delay interchange."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_graph as tg


class Graph(unittest.TestCase):
    def test_ties_do_not_constrain_free_logic(self):
        cells = {"g": "nor2b", "m": "mux"}
        functions = {"nor2b": tg.truth_table("!(A+!B_N)"), "mux": tg.truth_table("(!S*A0)+(S*A1)")}
        wires = {"g/A": "q/Q", "g/B_N": "t/L_LO", "m/A1": "g/Y", "m/A0": "u/Q",
                 "m/S": "v/Q", "r/D": "m/X"}
        self.assertEqual(tg.constant_pins(cells, wires, functions), {"g/B_N", "m/A1"})
        self.assertEqual(tg.constant_pins(cells, dict(wires, **{"g/B_N": "t/L_HI"}), functions), {"g/B_N"})
        with self.assertRaises(ValueError):
            tg.truth_table("A(B)")

    def test_timing_cycle_and_clock_reconvergence(self):
        edges = {"start": [("a", 0, 1), ("b", 1, 2)], "a": [("b", 0, 1)]}
        self.assertEqual(tg.order(edges, {"start"}), {"start": 1, "a": 2, "b": 3})
        with self.assertRaises(ValueError):
            tg.order(edges, {"start"}, clock=True)
        with self.assertRaises(ValueError):
            tg.order(dict(edges, b=[("a", 1, 3)]), {"start"})

    def test_disagreement_inside_rounding_window(self):
        lines = "a\t0\t-1\tq\t100\t9100000\tv\t100\t2\na\t1\t10\tu\t100\t7700000\tw\t100\t4"
        reference = {"a": ("q", 0, 77)}
        stats, extra = tg.compare(lines, reference)
        self.assertEqual(stats["hold"]["negative"], 1)
        self.assertEqual(stats["hold"]["outside_tolerance"], 0)
        self.assertEqual(stats["hold"]["sign_changes"], ["a"])
        self.assertEqual(stats["launch_checks"], 6)
        self.assertEqual(extra["a"]["hold"]["native_start"], "q")
        self.assertEqual(stats["setup"]["worst_fs"], 77)
        for broken in (lines.splitlines()[0], lines.replace("a\t1", "a\t0"), lines.replace("a\t1", "b\t1")):
            with self.assertRaises(ValueError):
                tg.compare(broken, reference)
