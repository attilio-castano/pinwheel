"""Check input choices at the observed fast hold and slow setup limits."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_ingress as ti


def inputs(fast=-274798, slow_room=924814):
    rows = {}
    for pvt, rst in zip(ti.tc.PVT, [fast, -416009, -325604], strict=True):
        row = {k: ("sink", 50000, 50000) for k in [*ti.TARGET, "ena"]}
        row["rst_n"] = "sink", rst, slow_room
        for i, h in enumerate([-439436, -331657, -223124, 45776, 11798, 380549, 119601, -38773]):
            row[f"ui_in[{i}]"] = "sink", h, 8000000
        rows["stress-MIN-" + pvt] = row
    return rows


def proposals(raw):
    cases = ti.margins(raw)
    selected = {key: "pass" if all(min(case[key][1:]) >= 0 for case in cases.values()) else "none"
                for key in next(iter(cases.values()))}
    return ti.choose(selected)


class Ingress(unittest.TestCase):
    def test_joint_fast_hold_and_slow_setup(self):
        extra, missing = proposals(inputs())
        self.assertFalse(missing)
        self.assertEqual(extra.pop("rst_n"), [ti.D3, ti.D1])
        self.assertEqual(extra, {f"ui_in[{i}]": [ti.D3] * n for i, n in enumerate([3, 2, 2, 1, 1, 0, 0, 1]) if n})
        self.assertNotIn("rst_n", proposals(inputs(-275000, 920000))[1])
        for raw in (inputs(-275001), inputs(slow_room=919999)):
            self.assertEqual(proposals(raw)[1], ["rst_n"])

    def test_no_clock_or_enable_delay(self):
        for pin in ("clk", "ena", "ui_in[8]"):
            with self.assertRaises(ValueError):
                list(ti.options(pin))
        raw = inputs()
        next(iter(raw.values())).pop("ui_in[0]")
        with self.assertRaises(ValueError):
            proposals(raw)
