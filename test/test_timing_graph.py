"""Negative controls for the board-independent delay interchange."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_graph as tg


class Graph(unittest.TestCase):
    def test_round_out_only_final_wire_inversions_under_both_limits(self):
        audit = []
        def hull(mode="INTERCONNECT", pin="uio_oe[0]", early=4180949, late=4180948):
            return tg.wire_hull(mode, "pw_output_0_1/X", pin, 0, early, late, audit)
        self.assertEqual(hull(), (4180948, 4180949))
        for bad in (dict(mode="IOPATH"), dict(pin="r/D"), dict(pin="uo_out[6]"),
                    dict(pin="uio_oe[1]"), dict(early=4180953), dict(early=0, late=-1),
                    dict(early=-1, late=0), dict(early=2000001, late=1999999),
                    dict(early=20000011, late=20000000), dict(early=4180948)):
            with self.assertRaises(ValueError):
                hull(**bad)
        self.assertEqual(audit, [dict(source="pw_output_0_1/X", output="uio_oe[0]", edge=0,
                                      early_as=4180949, late_as=4180948)])

        self.assertEqual(tg.wire_hull("INTERCONNECT", "pw_output_7_1/X", "uo_out[1]", 1,
                                     2189279, 2189277, audit), (2189277, 2189279))
        self.assertEqual(audit[-1]["early_as"], 2189279)
        self.assertEqual(audit[-1]["late_as"], 2189277)
        self.assertEqual(hull(early=10000010, late=10000000), (10000000, 10000010))
        with self.assertRaises(ValueError):
            tg.wire_hull("INTERCONNECT", "pw_output_7_0/X", "uo_out[1]", 1, 2189279, 2189277, audit)

    def test_rebuild_is_read_only_and_rejects_changed_graph(self):
        clk = {("clk", 0): [(("r/CLK", 0), 10, 11)]}
        data = {("r/launch", 0): [(("r/D", 0), 20, 21), (("r/D", 1), 22, 23)]}
        aperture = {("r/D", i, mode): 3 for i in (0, 1) for mode in ("HOLD", "SETUP")}
        parsed = clk | data, {"r"}, aperture, 0
        with tempfile.TemporaryDirectory() as work, patch.object(tg, "arcs", return_value=parsed):
            source = Path(work) / "source"
            source.write_text("")
            path = Path(work) / "graph.tsv"
            def make(verify):
                return tg.compile_case(source, source, {"r/D"}, path, verify=verify)
            self.assertEqual(make(False), make(True))
            text = path.read_text()
            for bad in (text + "extra\n", text[:-1], text.replace("\t22\t23", "\t20\t23")):
                path.write_text(bad)
                with self.assertRaises(ValueError):
                    make(True)
                self.assertEqual(path.read_text(), bad)

    def test_witness_paths_require_exact_rescore_and_continuity(self):
        results, events = [], []
        vertices = {1: ("l/launch", 0), 2: ("r/D", 0), 3: ("r/D", 1)}
        for e in (0, 1):
            results.append(f"r/D\t{e}\t7\tl/Q\t2\t9\tl/Q\t2\t2")
            for mode, slack, offset in [("hold", 7, 1), ("setup", 9, 13)]:
                events.extend([f"path\tr/D\t{e}\t{mode}\tl/Q\t{slack}\t2\t{offset}\t{e+2}",
                               "arc\t0\t1\t1\t2", f"arc\t1\t{e+2}\t3\t4"])
        def decode(rows):
            return tg.paths("\n".join(rows), vertices, {"r/D"}, "\n".join(results))
        self.assertEqual(len(decode(events)), 4)
        for bad in (events[:-1], events[:2] + events[3:], events[:1] + events[2:],
                    [s.replace("arc\t0\t1\t1", "arc\t0\t1\t0") for s in events]):
            with self.assertRaises(ValueError):
                decode(bad)

    def test_transition_inventory_and_polarity(self):
        lines = [f"i/S\ti/X\t{u}\t{v}\t{k}\t0\t0\t0.010000000\t0.020000000\n"
                 for u in "^v" for v in "^v" for k in (0, 1)]
        with tempfile.TemporaryDirectory() as temp:
            path = Path(temp) / "values"
            path.write_text("".join(lines))
            seen, active = tg.read_edges(path, set())
            self.assertEqual(seen, {("i/S", "i/X")})
            self.assertEqual(len(active), 4)
            self.assertEqual(active[("i/S", 1), ("i/X", 0)], [(950000000, 2100000000)])
            for flag in ("0\t1\t0", "0\t0\t1"):
                path.write_text("".join(lines).replace("1\t0\t0\t0.010", flag + "\t0.001"))
                self.assertEqual(tg.read_edges(path, {"i/S"}), (seen, active))
            # Only one side pinned. A partially disabled default edge has
            # a second legal transition even though its aggregate flag is set.
            _, partial = tg.read_edges(path, set())
            self.assertEqual(partial[("i/S", 1), ("i/X", 0)], [(950000000, 2100000000), (95000000, 2100000000)])
            for bad in (lines[:-1], lines + lines[:1], lines[:-1] + lines[:1], [],
                        [s.replace("1\t0\t0\t0.010", "0\t2\t0\t0.010") for s in lines],
                        [s.replace("1\t0\t0\t0.010", "1\t0.010") for s in lines]):
                path.write_text("".join(bad))
                with self.assertRaises(ValueError):
                    tg.read_edges(path, set())

    def test_conditional_defaults_need_all_side_inputs(self):
        cases = [("u/S", "u/X"), ("v/B", "v/Y")]
        kinds = {"u": "sg13cmos5l_mux2_1", "v": "sg13cmos5l_xnor2_1"}
        self.assertEqual(tg.fixed_conditions(cases, kinds, {"u/A1", "v/A"}), {"v/B"})
        self.assertEqual(tg.fixed_conditions(cases, kinds, {"u/A0", "u/A1", "v/B"}), {"u/S"})
        with self.assertRaises(ValueError):
            tg.fixed_conditions([("u/A0", "u/X")], kinds, set())

    def test_frontier_must_preserve_launch_and_credit(self):
        tg.same_extrema("a\t0\t1\tq\t8\t7\tr\t3\t2", "a\t0\t1\tq\t8\t7\tr\t3\t4")
        for bad in ("w\t8", "q\t7"):
            with self.assertRaises(ValueError):
                tg.same_extrema("a\t0\t1\tq\t8\t7\tr\t3\t2", f"a\t0\t1\t{bad}\t7\tr\t3\t4")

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
        self.assertEqual(stats["retained_scores"], 6)
        self.assertEqual(extra["a"]["hold"]["native_start"], "q")
        self.assertEqual(stats["setup"]["worst_fs"], 77)
        for broken in (lines.splitlines()[0], lines.replace("a\t1", "a\t0"), lines.replace("a\t1", "b\t1")):
            with self.assertRaises(ValueError):
                tg.compare(broken, reference)
