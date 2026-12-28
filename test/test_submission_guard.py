"""The guarded release keeps the old design and rail evidence separate."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_guard_activity as activity
import submission_guard_contacts as contacts
import submission_guard_power as power
from streaming_8x4_hold_cap_ir_readback import instance_voltages


class GuardTests(unittest.TestCase):
    def test_replay_rejects_changed_observation_or_silence(self):
        line = "STREAM_QUAD 1 2 3 4 5 6 7 8\n"
        expected = [tuple(range(1, 9))]
        activity.observed("VCD info\n" + line, expected)
        for text in ("", line * 2, line.replace("4", "5")):
            with self.assertRaises(ValueError):
                activity.observed(text, expected)
        self.assertIn("$dumpvars(0,dut)", activity.instrument())
        self.assertNotIn("/dev/stdin", activity.instrument())
        self.assertIn("read_vcd -scope streaming_quad_host_bridge/dut", power.analysis())
        self.assertNotIn("set_power_activity", power.analysis())
        self.assertNotIn("@", power.analysis())

    def test_census_requires_all_distinct_cell_voltages(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "VPWR-voltage.csv"
            header = "Instance,Terminal,Layer,X location,Y location,Voltage\n"
            a = "a,VDD,Metal1,0,1,1.199\n"
            b = "b,VDD,Metal1,0,2,1.198\n"
            pins = {("a", "VDD"), ("b", "VDD")}
            path.write_text(header + a + b)
            self.assertEqual(instance_voltages(root, "VPWR", pins, instances=2), {"a": 1.199, "b": 1.198})
            with self.assertRaises(ValueError):
                instance_voltages(root, "VPWR", pins)
            for bad in (a, a + a, a + b.replace("VDD", "VSS"), a + b.replace("1.198", "nan")):
                path.write_text(header + bad)
                with self.assertRaises(ValueError):
                    instance_voltages(root, "VPWR", pins, instances=2)

    def test_mirrored_projection_uses_bottom_metal_and_all_nodes(self):
        data = dict(fixed=dict(leaf_nm=[707520, 3462480, 1724160, 710640], orientation="FS"),
                    leaf_metal4_landings_nm={"via": [-730, -12910, 730, 12910]},
                    projected={"VPWR": 1}, contacts={"VPWR": [[723920, 4098720, "via"]]})
        rectangles = [(15.35, 0, 17.45, 710.64)]
        nodes = {(16400, 69600), (16400, 74400), (16400, 12000)}
        boxes = contacts.landings(data, "VPWR")
        self.assertEqual(boxes[0], dict(rail="VPWR", layer="Metal4", x_um=16.4, y_um=74.4,
                                        width_um=1.46, height_um=25.82))
        self.assertEqual(contacts.resolve(boxes, "VPWR", rectangles, nodes)[1],
                         [(16400, 69600), (16400, 74400)])
        for bad in (boxes * 2, [dict(boxes[0], x_um=30)], [dict(boxes[0], y_um=200)]):
            with self.assertRaises(ValueError):
                contacts.resolve(bad, "VPWR", rectangles, nodes)
        data["fixed"]["orientation"] = "N"
        with self.assertRaises(ValueError):
            contacts.landings(data, "VPWR")

    def test_diagnostic_input_tags_stay_local(self):
        for bad in ("", "../victim", "/tmp", None, "nested/tag"):
            with self.assertRaises(ValueError):
                power.local(bad)
