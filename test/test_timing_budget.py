"""Check fixed-arc budget arithmetic and group integrity without CAD files."""
from pathlib import Path
import sys
from unittest.mock import patch
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_budget as tb
import timing_derate as td
import timing_limit as tl
import timing_peer as tp


class Budget(unittest.TestCase):
    def test_peer_combines_independent_output_and_input_legs(self):
        rows = tp.benchmark("margin")
        paths = tp.pairs(rows)
        self.assertEqual(len(paths), 324)
        bounds = tuple(map(min, zip(*paths)))
        self.assertEqual(tp.window(bounds), (3385602506565, 5959489412525))
        next_cycle = tp.window(bounds, 6, 25)
        self.assertEqual(next_cycle, (3385602506565 + 19950 * tb.PS, 5959489412525 + 20025 * tb.PS))
        for bad in (rows * 2, rows.split("\n", 1)[1], rows.replace("MIN-", "TYP-")):
            with self.assertRaises(ValueError):
                tp.pairs(bad)
        with self.assertRaises(ValueError):
            tp.window(bounds, 2)
        with self.assertRaises(ValueError):
            tp.window(bounds, 5, -1)

    def test_derate_moves_propagation_only(self):
        graph = ("graph\t2\t4\t25000\t250\nc\t0\t1\t190\t315\n"
                 "l\t1\tport\t0\t4000\na\t1\t2\t95\t105\ne\t2\tp/D\t0\t1\t20\t120\n")
        self.assertEqual(td.reweight(graph, 5), graph)
        self.assertEqual(td.reweight(graph, 7), graph.replace("190\t315", "186\t321").replace("95\t105", "93\t107"))
        for bad in (graph.replace("190", "191"), graph.replace("315", "105")):
            with self.assertRaises(ValueError):
                td.reweight(bad, 7)
        observed = {"min": {"p": ("x", -1, 100)}}
        key = ("min", "p")
        fixed = {key: (10000000,) * 3}
        self.assertTrue(td.compare([{key: (-1,) * 3}, fixed], 715, observed)["agrees"])
        self.assertFalse(td.compare([{key: (0,) * 3}, fixed], 715, observed)["agrees"])
        self.assertFalse(td.compare([{key: (-1,) * 3}, {key: (20000001,) * 3}], 715, observed)["agrees"])
        for bad in ("min\tp\t-1\t0\nmin\tp\t-1\t0", "wrong"):
            with self.assertRaises(ValueError):
                td.parse(bad)

    def test_first_derate_crossing_requires_an_attained_line(self):
        rows = {("min", "p"): (7, 2, -3), ("max", "q"): (8, 4, -1)}
        self.assertEqual(td.boundary(rows)["safe_through_bp"], 740)
        self.assertEqual(td.band((7, 2, -3), 740), (0, 0))
        self.assertEqual(td.band((8, 4, -1), 740), (200, 240))
        self.assertEqual(td.boundary({("c", "r"): (3, 2, 0)})["safe_through_bp"], 800)
        for row in [(6, 2, -3), (8, 2, -3), (0, -1, -2), (5, 6, 7)]:
            with self.assertRaises(ValueError):
                td.boundary({("c", "r"): row})

    def test_joint_derate_crossing_can_move_toward_stock(self):
        def series(first):
            return {str(i): {"worst": [[10 - i], [first - i]]} for i in range(4, 9)}
        for i in (5, 6, 7):
            self.assertEqual(td.center(series(i)), i)
            self.assertEqual(td.boundary({("c", "p"): (7, 2, -3)}, i)["safe_through_bp"], i * 100 + 40)
            self.assertEqual(td.band((7, 2, -3), i * 100 + 40, i), (0, 0))
            self.assertEqual(td.boundary({("c", "p"): (3, 2, 1)}, i)["safe_through_bp"], (i + 1) * 100)
        self.assertEqual(td.center(series(9)), 7)
        broken = series(5)
        del broken["4"]
        for bad in (broken, series(4), series(5) | {"7": {"worst": [[2], [5]]}}):
            with self.assertRaises(ValueError):
                td.center(bad)

    def test_independent_crossings_use_local_slopes_in_both_modes(self):
        series = {str(i): {"worst": [[74 - 10 * i], [51 - 10 * i]]} for i in range(4, 9)}
        key = ("c", "q")

        def sample(folder, tests, base):
            return [{key: tuple(tests[str(j)]["worst"][k][0] for j in range(base - 1, base + 2))}
                    for k in range(2)]

        with patch.object(td, "chords", side_effect=sample):
            limits = {m: td.boundary(rows, b) for m, b, rows in td.intervals(None, series)}
        self.assertEqual(td.challenges(limits), [510, 511, 740, 741])
        limits["hold"] = td.boundary({key: (2, 1, 0)})
        self.assertEqual(td.challenges(limits), [510, 511, 800])
        self.assertEqual(td.band((-9, -19, -29), 741, 7), (-2310, -2310))
        self.assertEqual(td.center(series), 5)
        with self.assertRaises(ValueError):
            td.center(series, 2)

    def test_real_chip_class_counts_and_edge_bounds(self):
        expected = {
            "frozen": (-15122269365, 1925691499785),
            "protect": (26515046595, 1931563559915),
            "margin": (27515300640, 1934725791415),
            "return": (27521236765, 1962497342045),
            "aperture": (27521235530, 1966745920350),
            "drive": (27521235530, 1943758206720),
            "shield": (27521236765, 1944152393325),
            "widen": (27521236765, 1952748726125),
            "skew": (27521236765, 1952841132855),
            "guard": (27717773310, 1954035167875),
        }
        period, uncertainty = tb.REPLAY["edge"][:2]
        self.assertEqual(tb.BENCHMARKS.keys(), expected.keys())
        for name, bounds in expected.items():
            corners = {k: [] for k in tb.tc.CORNERS}
            for row in tb.benchmark(name).read_text().splitlines():
                corner, measurement = row.split("\t", 1)
                corners[corner].append(measurement)
            holds, setups = [], []
            for rows in corners.values():
                for group, (h, s) in tb.unpack("\n".join(rows)).items():
                    dh, ds = tb.changes(tb.REPLAY["edge"], group)
                    holds.append(h[0] + dh)
                    setups.append(s[0] + ds)
            self.assertEqual((min(holds) + uncertainty * tb.PS,
                              (period - uncertainty) * tb.PS - min(setups)), bounds)

    def test_uncertainty_bracket_needs_a_measured_failure(self):
        unit = tb.PS
        def query(params):
            return [(h * unit // 1000 - (params[1] - 250) * unit, "corner", "src", "pin")
                    for h in (15150, 99999)]
        value, profiles = tl.bracket(query)
        self.assertEqual(value, 265150 * tb.tg.FS)
        self.assertEqual([v["uncertainty_ps"] for v in profiles.values()], [265, 266])
        before = {"edge-" + c: {"d/D": ("q/Q", 15150, 99999)} for c in tb.tc.CORNERS}
        after = {p + "-" + c: {"d/D": ("q/Q", 15150 - d, 99999 - d)}
                 for c in tb.tc.CORNERS for p, d in (("floor", 15000), ("above", 16000))}
        observed = tl.compare(before, after, profiles)
        self.assertEqual(observed["floor"]["hold_fs"], 150)
        self.assertEqual(observed["above"]["hold_fs"], -850)
        for c in tb.tc.CORNERS:
            after["above-" + c] = after["floor-" + c]
        with self.assertRaises(ValueError):
            tl.compare(before, after, profiles)
        with self.assertRaises(ValueError):
            tl.bracket(lambda _: [(-300 * unit,)])

    def test_acceptance_checks_noncritical_endpoints_in_the_early_cases(self):
        def result(**change):
            values = {c: {"compared": {p: {k: dict(endpoints=6051, minimum=tb.PS, max_abs_delta_fs=1,
                                                        sign_changes=[], outside_10fs=0)
                                           for k in ("hold", "setup")} for p in tb.REPLAY}}
                      for c in tb.tc.CORNERS}
            values[tb.tc.CORNERS[-1]]["compared"]["edge"]["hold"].update(change)
            return tb.summary(dict(cases=values))
        self.assertTrue(result()["passed"])
        for bad in (dict(minimum=-1), dict(max_abs_delta_fs=20000), dict(sign_changes=["r/D"])):
            self.assertFalse(result(**bad)["passed"])
        with self.assertRaises(ValueError):
            result(endpoints=6050)

    def test_signed_terms(self):
        for key in tb.COUNTS:
            self.assertEqual(tb.changes(tb.STOCK, key), (0, 0))
        self.assertEqual(tb.changes(tb.REPLAY["edge"], ("internal", "register")), (0, 0))
        self.assertEqual(tb.changes(tb.REPLAY["edge"], ("internal", "port")), (-3800 * tb.PS, 0))
        self.assertEqual(tb.changes(tb.REPLAY["early"], ("rst_n", "port")), (-7600 * tb.PS, 0))
        change = (25000, 300, -20, 4100, 300, 3900)
        self.assertEqual(tb.changes(change, ("ena", "port")), (-7770 * tb.PS, 4950 * tb.PS))
        self.assertEqual(tb.changes(change, ("ena", "register")), (-4070 * tb.PS, 4850 * tb.PS))

    def test_witness_matches_covered_class(self):
        paths = ("internal\tregister\tb/D\t0\t-1\tx/Q\t35\ty/Q\n"
                 "internal\tregister\tb/D\t1\t2\ty/Q\t20\tx/Q\n"
                 "ena\tregister\tb/D\t0\t400000000001\tena\t1000000\tena\n")
        limits = ("internal\tregister\t2\t-1\tb/D@0\tx/Q\t20\tb/D@1\tx/Q\n"
                  "ena\tregister\t1\t400000000001\tb/D@0\tena\t1000000\tb/D@0\tena\n")
        reference = {k: {"b/D": ("x/Q", 0, 0)} for k in tb.REPLAY}
        with patch.object(tb, "COUNTS", {("internal", "register"): 2, ("ena", "register"): 1}):
            got = tb.compare(paths, limits, reference)
            # A sub-femtosecond negative stays negative even if the timer displays zero.
            self.assertEqual(got["edge"]["hold"]["sign_changes"], ["b/D"])
            self.assertEqual(got["stock"]["setup"]["minimum"], 20)
            for wrong in (limits.replace("b/D@1", "b/D@0"), limits.replace("-1", "1"), limits + limits):
                with self.assertRaises(ValueError):
                    tb.compare(paths, wrong, reference)
            for wrong in (paths + paths, paths.replace("ena\t1000000", "x/Q\t1000000"),
                          paths.replace("b/D\t1", "b/D\t0"), paths.replace("register", "port")):
                with self.assertRaises(ValueError):
                    tb.compare(wrong, limits, reference)
