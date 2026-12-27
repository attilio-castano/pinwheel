"""Exercise matching, path changes and forecast failures on paired graphs."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_spillover as pair


def toy(new):
    arcs = [(1, 2, 300, 390), (1, 2, 315, 404), (2, 3, 6, 11), (1, 3, 750, 860)] if new else [
        (1, 2, 400, 600), (1, 2, 430, 590), (2, 3, 8, 13), (1, 3, 800, 850)]
    clock = [(0, 1, 7, 22), (1, 2, 90, 92), (1, 3, 305, 410)] if new else [
        (0, 1, 0, 0), (1, 2, 100, 120), (1, 3, 300, 385)]
    rows = [("graph", 4, 4, 20 * pair.tg.NS, pair.tg.NS // 4),
            *(("c", *arc) for arc in clock), *(("a", *arc) for arc in arcs),
            ("l", 1, "launch/Q", 2, 0), ("e", 3, "end/D", 0, 3, *((20, 80) if new else (28, 60)))]
    return "\n".join("\t".join(map(str, r)) for r in rows) + "\n"


def read(raw):
    ids = {i: i for i in range(4)}
    return pair.read(raw, ids, ids)


class Paired(unittest.TestCase):
    def test_reroute_meets_target_and_refutes_some_unchanged_path_estimates(self):
        stats = pair.summarize(pair.benchmark("drive"))
        for rate in (5, 6):
            for mode, totals in (("hold", (27, 11, 88)), ("setup", (0, 63, 63))):
                row = stats[rate, mode]
                self.assertEqual(row[:3], totals)
                self.assertLessEqual(row[3], row[4])
                self.assertLess(row[4], 0)
                self.assertGreaterEqual(row[-1], pair.cut.RATES[rate] * pair.tb.PS)

    def test_ordered_deltas_handle_clock_inversions_and_parallel_arcs(self):
        before, after = read(toy(False)), read(toy(True))
        raw, potential = pair.delta(before, after, [(1, 2)], 200, 120)
        _, clocks, arcs, _, ends = read(raw)
        self.assertEqual(potential, 176)
        self.assertEqual(clocks[1, 2], (-28, -10))
        self.assertEqual(clocks[1, 3], (5, 25))
        self.assertEqual(arcs[1, 2], (100, 100, 1))
        self.assertEqual(arcs[2, 3], (-2, -2, 1))
        self.assertEqual(arcs[1, 3], (-50, 186, 1))
        self.assertEqual(ends[3, "end/D", 0, 3], (-8, 20))
        raw, potential = pair.delta(before, before, [], 0, 0)
        self.assertEqual(potential, 0)
        self.assertTrue(all(x == y == 0 for x, y, _ in read(raw)[2].values()))

    def test_renumber_pins_but_reject_different_topology_and_multiplicity(self):
        self.assertEqual(pair.renumber({1: "a", 2: "b"}, {2: "a", 1: "b"}), {0: 0, 2: 1, 1: 2})
        for other in ({1: "b"}, {1: "a", 2: "a"}, {1: "a", 2: "c"}):
            with self.assertRaises(ValueError):
                pair.renumber({1: "a", 2: "b"}, other)
        old, new = read(toy(False)), toy(True)
        for change in (new.replace("end/D", "other/D"), new.replace("launch/Q", "other/Q"),
                       new.replace("a\t1\t2\t315\t404\n", ""), new.replace("c\t1\t2", "c\t3\t2")):
            with self.assertRaises(ValueError):
                pair.delta(old, read(change), [(1, 2)], 200, 120)
        for pins in ([(1, 2)] * 2, [(2, 1)]):
            with self.assertRaises(ValueError):
                pair.delta(old, read(new), pins, 200, 120)

    def test_class_loss_refutes_a_gain_but_lower_bound_alone_does_not(self):
        corner = "MAX-" + pair.tc.PVT[1]
        key = 6, corner, "rst_n", "register"
        rows = {key: pair.cut.parse(pair.cut.benchmark("aperture"))[key]}
        h, s = rows[key][:2]
        # Compare a layout to itself while forecasting a 120 ps speedup.
        missing = 120 * pair.tb.PS
        prefix = f"6\t{corner}\trst_n\tregister\t"
        suffix = "\trst_n\tengine.frontend._1511_/D@0"
        a = prefix + f"hold\t-3\t0\t{h}\t{h}" + suffix
        b = prefix + f"setup\t{-missing}\t{-missing}\t{s+missing}\t{s}" + suffix
        checked = pair.check(a + "\n" + b, rows, rows)
        self.assertEqual(checked[key, "hold"][:2], (-3, 0))
        self.assertEqual(checked[key, "setup"][:2], (-missing, -missing))
        for bad in (a, a + "\n" + a, a + "\n" + b.replace(str(s + missing), str(s)),
                    a.replace("-3", "1") + "\n" + b, a + "\n" + b.replace("rst_n", "ena")):
            with self.assertRaises(ValueError):
                pair.check(bad, rows, rows)
