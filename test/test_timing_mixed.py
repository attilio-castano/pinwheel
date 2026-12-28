"""Local arc variation, lower bounds and signed whole-fs conversion."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_mixed as mix


def graph(lo, hi, hold, setup):
    return (f"graph\t2\t3\t20\t1\nc\t0\t1\t{lo}\t{hi}\na\t1\t2\t{lo}\t{hi}\n"
            f"l\t1\tstart\t1\t0\ne\t2\tend\t0\t1\t{hold}\t{setup}\n")


class Mixed(unittest.TestCase):
    def test_separate_wire_models_hide_an_internal_crc_limit(self):
        rows = mix.parse(mix.benchmark("aperture"))
        h, s = mix.limits(rows, 5)
        self.assertEqual((h[0], s[0]), (-2945828485, -9794787285))
        self.assertEqual(h[2:], ("engine.frontend._1439_/D@1", "engine.frontend._1435_/Q"))
        self.assertEqual(s[2:], ("engine.core._2918_/D@0", "rst_n"))
        self.assertGreater(min(v[1] for k, v in rows.items() if k[0] == 5), 0)
        self.assertEqual(mix.limits(rows, 6)[0][0], -4033893762)

    def test_reconcile_mixed_reference_with_complete_models(self):
        rows = mix.parse(mix.benchmark("aperture"))
        cases = mix.cut.parse(mix.cut.benchmark("aperture"))
        mix.match_models(rows, cases)
        key = next(iter(rows))
        h, reference, pin, start = rows[key]
        rows[key] = h, reference + 1, pin, start
        with self.assertRaises(ValueError):
            mix.match_models(rows, cases)

    def test_merge_clock_data_and_check_endpoints_on_adverse_side(self):
        a, b, c = graph(1, 2, -5, 8), graph(2, 3, -3, 6), graph(1, 5, -4, 7)
        self.assertEqual(mix.envelope([a, b, c]), graph(1, 5, -3, 8))
        self.assertEqual(mix.envelope([a] * 3), a)
        for bad in ([a, b], [a, b, c + "x\n"], [a, b, c.replace("start", "other")],
                    [a, b, c.replace("end", "new")], [a, b, c.replace("a\t1", "a\t0")]):
            with self.assertRaises(ValueError):
                mix.envelope(bad)

    def test_minimize_across_launch_classes_then_round_down(self):
        unit = mix.tg.FS
        text = (f"internal\tregister\tp/D\t0\t{unit}\tq/Q\t{unit-1}\tr/Q\n"
                f"rst_n\tregister\tp/D\t1\t{2*unit}\trst_n\t{4*unit}\trst_n\n")
        adjustments = {("internal", "register"): (0, 0), ("rst_n", "register"): (-2*unit-1, 0)}
        self.assertEqual(mix.scores(text, adjustments), {"p/D": ("rst_n", -1, 0)})

    def test_every_class_and_edge_bound_is_needed(self):
        lines = []
        for pvt in mix.tc.PVT:
            for src, dst in mix.tb.COUNTS:
                pin = "engine.frontend._1439_/D" if dst == "register" else "uo_out[0]"
                start = "engine.core._0435_/Q" if src == "internal" else src
                for mode in (0, 1):
                    lines.append(f"5\t{pvt}\t{src}\t{dst}\t{mode}\t-1\t7\t{pin}@0\t{start}")
        self.assertEqual(len(mix.parse("\n".join(lines))), 84)
        for bad in (lines[1:], lines + lines[:1], [lines[0].replace("-1", "8"), *lines[1:]],
                    [lines[0].replace("0435", "0001"), *lines[1:]], [lines[0].replace("@0", "@2"), *lines[1:]]):
            with self.assertRaises(ValueError):
                mix.parse("\n".join(bad))
