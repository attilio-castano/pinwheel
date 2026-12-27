"""Exercise the offline shuttle evidence checks without fetching a shuttle or running CAD."""
from copy import deepcopy
from itertools import combinations
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_parent as parent
import submission_parent_power as power
import submission_selector as selector


class ParentTests(unittest.TestCase):
    def test_shuttle_model_workaround_changes_only_six_raw_z_buffers(self):
        template = "  buf (Z, raw_Z);\n  buf (Z, other);\n  buf (A, raw_Z);\n"
        self.assertEqual(selector.tristate_model(template * 6),
                         template.replace("buf (Z, raw_Z);", "assign Z = raw_Z;") * 6)
        for n in (0, 5, 7):
            with self.assertRaisesRegex(ValueError, "tri-state buffers"):
                selector.tristate_model(template * n)

    def test_mirror_and_merge_only_touching_power_pads(self):
        lef = """SIZE 10 BY 5 ;
        PIN VPWR
          LAYER Metal4 ;
          RECT 1 0 3 1 ;
          RECT 1 0 3 3 ;
          RECT 1 3 3 4 ;
        END VPWR"""
        for orient, x, y in (("N", 1, 0), ("S", 7, 1), ("FN", 7, 0), ("FS", 1, 1)):
            expected = [(20 + x * 1000, 30 + y * 1000, 2020 + x * 1000, 4030 + y * 1000)]
            self.assertEqual(power.pads(lef, (20, 30, orient), "VPWR"), expected)
        for broken in (lef.replace("1 3 3 4", "1 3.005 3 4"), lef.replace("Metal4", "Metal3"),
                       lef.replace("1 0 3 1", "1 0 11 1")):
            with self.assertRaises(ValueError):
                power.pads(broken, (0, 0, "FS"), "VPWR")

    def test_four_row_switch_uses_eight_offset_straps(self):
        ys = power.rows(3462480, 710640, 4)
        self.assertEqual(ys, list(range(3539970, 4095631, 79380)))
        # An incomplete global grid cannot predict contact locations.
        with self.assertRaisesRegex(ValueError, "Unexpected parent grid"):
            power.global_stripes("TopMetal1 12000 + SHAPE STRIPE ( 358440 483840 ) ( 5041560 483840 )")

    def test_record_relocation_and_reject_changes_to_the_existing_list(self):
        old = dict(macro="existing", repo="upstream", commit="1" * 40, address=12, tiles="1x1")
        moved = dict(old, address=17)
        pinwheel = dict(old, macro=parent.TOP, repo=parent.LOCAL, commit="0" * 40, tiles="8x4", address=110)
        result = parent.compare_indexes([old], [moved, pinwheel])
        self.assertEqual(result["moved"], ["existing"])
        for candidate in ([pinwheel], [old], [old, pinwheel, pinwheel], [dict(old, commit="2" * 40), pinwheel],
                          [old, dict(pinwheel, repo="public")], [old, dict(pinwheel, tiles="4x4")]):
            with self.subTest(candidate=candidate), self.assertRaises(ValueError):
                parent.compare_indexes([old], candidate)

    def test_preserve_every_original_position_and_connection(self):
        original = [dict(name="one", x=4, y=3, analog={}), dict(name="two", x=6, y=3, analog={})]
        leaf = dict(name=parent.NAME, width=8, height=4)
        self.assertEqual(parent.check_slots(original, [leaf, *reversed(original)]), leaf)
        for changed in (dict(x=3), dict(analog={0: 2}), dict(name="two")):
            with self.assertRaises(ValueError):
                parent.check_slots(original, [dict(original[0], **changed), original[1], leaf])

    def test_all_pin_swaps_and_the_switch_enable_are_observable(self):
        ports = dict(iw=list(range(18)), ow=list(range(18, 42)), ena=[42], pg_ena=[43])
        pins = dict(clk=[0], rst_n=[1], ui_in=list(range(2, 10)), uio_in=list(range(10, 18)), ena=[42],
                    uo_out=list(range(18, 26)), uio_out=list(range(26, 34)), uio_oe=list(range(34, 42)))
        module = dict(ports={k: dict(bits=v) for k, v in ports.items()}, cells={
            "design": dict(type=parent.TOP, connections=pins),
            "switch": dict(type=parent.SWITCH, connections={"ctrl": [43]}),
        })
        parent.check_ports(module)
        positions = [(bits, i) for c in module["cells"].values()
                     for bits in c["connections"].values() for i in range(len(bits))]
        self.assertEqual(len(positions), 44)
        for (a, i), (b, j) in combinations(positions, 2):
            a[i], b[j] = b[j], a[i]
            with self.assertRaisesRegex(ValueError, "changed a pin"):
                parent.check_ports(module)
            a[i], b[j] = b[j], a[i]
        broken = deepcopy(module)
        broken["ports"]["iw"]["bits"][0] = "0"
        with self.assertRaisesRegex(ValueError, "Malformed"):
            parent.check_ports(broken)


if __name__ == "__main__":
    unittest.main()
