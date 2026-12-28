"""Guard calculations and compact endpoint table coverage for the 8×4."""
import itertools
from pathlib import Path
import sys
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_capacity as cap
from timing_output import OUTPUTS


class Capacity(unittest.TestCase):
    def test_frozen_table_includes_tight_unmodified_registers(self):
        origins = cap.benchmark("frozen")
        regs = {p: v for p, v in origins.items() if p.endswith("/D")}
        self.assertEqual(len(regs), 6039)
        self.assertEqual(sum(h < 0 for h, _ in origins.values()), 4293)
        self.assertEqual(min(h for h, _ in origins.values()), -56632)
        self.assertEqual(len(cap.partition(regs)), 18)
        self.assertEqual(cap.bounds(regs), ((26517, "engine.frontend._1100_/D"),
                                            (277552, "engine.frontend._1105_/D")))
        with self.assertRaises(ValueError):
            cap.compact(dict.fromkeys(regs, "keep"))

    def test_register_only_advance_on_the_routed_85_edit_design(self):
        points = cap.benchmark("skew")
        regs = {p: v for p, v in points.items() if p.endswith("/D")}
        cells, ideal = cap.bounds(regs)
        self.assertEqual(cells, (27167, "engine.core._1787_/D"))
        self.assertEqual(ideal, (151409, "engine.frontend._1102_/D"))
        self.assertEqual(min(min(v) for p, v in points.items() if p not in regs), 288092)
        self.assertEqual(sum(h < 25000 for h, _ in regs.values()), 0)
        self.assertEqual(sum(h < 27166 for h, _ in regs.values()), 35)

    def test_bounds_are_tight_over_small_signed_inputs(self):
        with patch.dict(cap.tc.LOCAL, {"keep": (0, 0), "cell": (2, 4)}, clear=True):
            for h, s in itertools.product(range(-5, 9), repeat=2):
                listed, ideal = cap.bounds({"p": (h, s)})
                self.assertEqual(listed, (max(min(h, s), min(h + 2, s - 4)), "p"))
                self.assertEqual(ideal, (max(min(h + d, s - d) for d in range(15)), "p"))

    def test_changed_net_effects_alter_the_catalogue_limit_only(self):
        rows = {"r/D": (-10, 35)}
        keep = {"keep": (0, 0)}
        trial = dict(keep, candidate=(14, 25))
        self.assertEqual(cap.bounds(rows, keep), ((-10, "r/D"), (12, "r/D")))
        self.assertEqual(cap.bounds(rows, trial), ((4, "r/D"), (12, "r/D")))
        with self.assertRaises(ValueError):
            cap.bounds(rows, {"keep": (100, 200)})

    def test_frontier_contains_the_limiting_points(self):
        rows = {"a": (1, 900), "b": (3, 300), "c": (3, 300), "d": (1, 990), "e": (6, 400)}
        groups = cap.partition(rows)
        self.assertEqual(groups, {"a": ["d"], "b": ["c", "e"]})
        self.assertEqual(cap.bounds(rows), cap.bounds({p: rows[p] for p in groups}))

    def test_batched_endpoint_order_and_integrity(self):
        points = {p: (7, -i) for i, p in enumerate(
            [f"engine.{m}._{j:04d}_/D" for m, a, b in (("core", 387, 5023), ("frontend", 218, 1621))
             for j in range(a, b)] + sorted(OUTPUTS))}
        text = cap.pack(points)
        self.assertEqual(cap.unpack(text), points)
        for bad in (text.replace("0387", "0388", 1), text.replace("7,0", "7,-0", 1),
                    text.replace("7,0", "7,0,0", 1), text.replace("7,0\t", "", 1), text + text):
            with self.assertRaises(ValueError):
                cap.unpack(bad)
        del points["uo_out[3]"]
        with self.assertRaises(ValueError):
            cap.pack(points)
