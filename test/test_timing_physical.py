"""Negative controls for alternate extraction, routing guides and derivative views."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_guides as tg
import timing_resistance as tr
import timing_views as tv


class PhysicalInputs(unittest.TestCase):
    def test_resegmentation_retains_terminals_and_total_to_one_printed_unit(self):
        raw = (b"*C_UNIT 1 PF\n*NAME_MAP\n*1 wire\n*2 pin\n*D_NET *1 0.018343\n"
               b"*CONN\n*I *2:D I\n*CAP\n1 *2:D 0.018343\n*END\n")
        alternate = raw.replace(b"0.018343", b"0.0183429")
        self.assertEqual(tr.compare_networks(raw, alternate, 1),
                         dict(changed_totals=1, largest_change_pf=1e-7))
        for a, b in [(b"0.018343", b"0.0183428"), (b"0.018343", b"0"), (b"*2:D", b"*2:A"),
                     (b"*CONN", b"*CAP"), (b"*1 wire", b"*1 moved")]:
            with self.assertRaises(ValueError):
                tr.compare_networks(raw, raw.replace(a, b), 1)

    def test_keep_current_geometry_in_resistance_overlay(self):
        old = "LAYER Metal1\n  RESISTANCE RPERSQ 0.135 ;\n  RECT old\n"
        current = old.replace("old", "new")
        alt = old.replace("0.135", "0.085")
        self.assertEqual(tr.overlay(current, old, alt), alt.replace("old", "new"))
        for extra in (alt + "END\n", alt.replace("old", "changed"), alt.replace("RESISTANCE", "CAPACITANCE")):
            with self.assertRaises(ValueError):
                tr.overlay(current, old, extra)

    def test_corridor_only_for_a_clear_two_pin_detour(self):
        rects = [(72000, 72000, 79200, 79200, "Metal1"), (72000, 72000, 432000, 79200, "Metal3"),
                 (100800, 72000, 108000, 79200, "Metal1")]
        candidate = tg.corridor(rects, 200000)
        self.assertEqual(candidate["direct_nm"], 28800)
        self.assertEqual(candidate["boxes"][:2], [rects[0], rects[2]])
        self.assertEqual([v[4] for v in candidate["boxes"][2:]], ["Metal2", "Metal3", "Metal4"])
        self.assertIsNone(tg.corridor(rects, 400000))
        self.assertIsNone(tg.corridor(rects[:2], 200000))
        self.assertIsNone(tg.corridor([*rects, (90000, 0, 97200, 7200, "Metal1")], 200000))
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "example"
            path.write_text("a\n(\n" + "".join(" ".join(map(str, r)) + "\n" for r in rects) + ")\n")
            self.assertEqual(tg.groups(path, {"a"}), {"a": rects})
            path.write_text(path.read_text().replace("Metal3", "Metal5"))
            with self.assertRaises(ValueError):
                tg.groups(path, {"a"})

    def test_derived_inputs_never_alias_the_frozen_release(self):
        config = tv.config()
        self.assertEqual((config["CLOCK_PERIOD"], config["RT_MAX_LAYER"]), (20, "Metal4"))
        self.assertEqual(len(config["CELL_LIBS"][config["DEFAULT_CORNER"]]), 1)
        with tempfile.TemporaryDirectory() as tmp:
            example = Path(tmp) / "altered.odb"
            example.write_text("changed")
            with self.assertRaises(ValueError):
                tv.source(example)
            with self.assertRaises(ValueError):
                tv.validate(example.parent, Path(tmp))
        modified = tv.layout.request()
        modified["input_sha256"]["/input/actual.gds"] = "derivative"
        self.assertEqual(tv.layout.request()["input_sha256"]["/input/actual.gds"], tv.release.GDS)
