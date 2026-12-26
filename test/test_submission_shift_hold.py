"""Direction and coverage controls for the two observed shift paths."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_shift_hold as shift


class ShiftTests(unittest.TestCase):
    def test_distinguish_selected_launch_and_still_selected_transfer(self):
        rows = [["x"] * 4, ["010100", "101100", "110000", "000100"]]
        a, b = (shift.count(rows, i) for i in range(2))
        self.assertEqual(a["rise"], dict(launches=1, still_selected=0, first_edge=2))
        self.assertEqual(b["fall"], dict(launches=1, still_selected=1, first_edge=2))
        self.assertIsNone(a["fall"]["first_edge"])
        self.assertIsNone(b["rise"]["first_edge"])
        for bad in ["x00100", "100100", "001100", "101000"]:
            rows[1][-1] = bad
            with self.assertRaises(ValueError):
                shift.count(rows, 1)

    def test_polarity_and_exact_intermediate_pins(self):
        corner = shift.CORNERS[0]
        text = ""
        for name, pins in shift.PINS.items():
            start, end = [shift.reply.FRONT + pins[i][:-2] for i in (0, 2)]
            for edge, sign in (("rise", "^"), ("fall", "v")):
                text += f"PINWHEEL_SHIFT {name} {edge}\nStartpoint: {start} FF\nEndpoint: {end} FF\nPath Type: min\n"
                gates = [shift.reply.FRONT + p[:-2] + ("/X" if p.endswith(".S") else "/Y") for p in pins[3:]]
                for gate in (start + "/Q", *gates, end + "/D"):
                    text += f" 0.123 {sign} {gate} (sg13cmos5l_example)\n"
                text += " -0.003124 slack (VIOLATED)\n"
        text += f"PINWHEEL_ELECTRICAL_COMPLETE {corner}\n"
        self.assertEqual(shift.read_paths(text, corner)["crc"]["fall"], -0.003124)
        for old, new in [(" v ", " ^ "), ("_0242_", "_0243_"), ("_2055_", "_2056_"),
                         ("crc fall", "crc rise"), ("COMPLETE", "INCOMPLETE"), ("(VIOLATED)", "(MET)")]:
            with self.assertRaises(ValueError):
                shift.read_paths(text.replace(old, new), corner)

    def test_missing_limit_is_not_a_pass(self):
        text = ("PINWHEEL_LIMIT max_slew\np 2.0 1.0 1.0 (MET)\nPINWHEEL_VIOLATORS max_slew\n"
                "PINWHEEL_LIMIT max_capacitance\np 0.3 0.4 -0.1 (VIOLATED)\nPINWHEEL_VIOLATORS max_capacitance\n"
                "one (VIOLATED)\ntwo (VIOLATED)\n"
                "PINWHEEL_LIMIT max_fanout\nPINWHEEL_VIOLATORS max_fanout\nPINWHEEL_SHIFT\n")
        values = shift.read_limits(text)
        self.assertEqual(values["max_capacitance"]["violations"], 2)
        self.assertEqual(values["max_capacitance"]["margin"], -0.1)
        self.assertFalse(values["max_fanout"]["reported"])
        for removed in ("PINWHEEL_LIMIT max_slew", "-0.1 (VIOLATED)", "PINWHEEL_VIOLATORS max_fanout", "0.4", "-"):
            with self.assertRaises(ValueError):
                shift.read_limits(text.replace(removed, ""))
