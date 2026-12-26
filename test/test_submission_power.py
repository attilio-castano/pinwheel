"""The return voltage must come from the same cell as the supply."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_power as power


class PowerTests(unittest.TestCase):
    def test_cell_local_voltage_instead_of_sum_of_spatial_extrema(self):
        cell, voltage = power.differential(dict(VPWR={"a": 1.17, "b": 1.18}, VGND={"b": 0.03, "a": 0.005}))
        self.assertEqual(cell, "b")
        self.assertAlmostEqual(voltage, 1.15)

    def test_missing_or_substituted_rail_cell(self):
        for ground in ({}, {"b": 0.01}, {"a": 0.01, "b": 0.01}):
            with self.assertRaises(ValueError):
                power.differential(dict(VPWR={"a": 1.19}, VGND=ground))

    def test_changed_authority_rejected_before_parsing(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "ir-em-readback.json").write_text("{}")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                power.checked(root, "ir-em-readback.json", power.REPORTS["ir-em-readback.json"])


if __name__ == "__main__":
    unittest.main()
