"""Cross-check the archived return load projection and its controls."""
from decimal import Decimal
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_load as load


class Load(unittest.TestCase):
    def test_coupling_and_receiver_both_matter(self):
        body = ("*CONN\n*P um_ow[408] I\n*I *1:A1 I *D sg13cmos5l_mux4_1\n"
                "*I *2:A I *D sg13cmos5l_antennanp\n*CAP\n"
                "1 *1:A1 0.003\n2 *1:A1 *3:X 0.001\n*RES\n")
        self.assertEqual(load.wire(Decimal("0.004"), body), (Decimal("0.003"), Decimal("0.005")))
        for bad in (body.replace("A1 I", "A2 I"), body.replace("0.003", "0.0031"),
                    body.replace("0.001", "-0.001"), body.replace("*I *2", "*I *3:A I *D x\n*I *2")):
            with self.assertRaises(ValueError):
                load.wire(Decimal("0.004"), bad)

    def test_load_writes_preserve_untimed_pins(self):
        old = "set_load $cap_load [all_outputs]"
        values = {p: [4100, 12001] for p in load.to.OUTPUTS}
        for i, value in enumerate(("0.004100", "0.012001")):
            text = load.constraints(old, values, i)
            self.assertEqual(text.count("$cap_load"), 1)
            self.assertEqual(text.count(value), 12)
            for p in load.PORTS:
                self.assertEqual(text.count(p), 1)
        for bad in (old * 2, old.replace("all_outputs", "all_inputs")):
            with self.assertRaises(ValueError):
                load.constraints(bad, values, 0)
        with self.assertRaises(ValueError):
            load.constraints(old, {**values, "uio_out[7]": [4000, 6000]}, 0)

    def test_register_separation_and_resistance_control(self):
        data = {}
        for corner in load.tc.CORNERS:
            for model in load.MODELS:
                for i, level in enumerate(load.LEVELS):
                    pins = {p: ("x", i, 99 - i) for p in load.to.OUTPUTS}
                    data[f"{model}_{level}_pads-{corner}"] = {**pins, "p/D": ("y", 10, 20)}
        self.assertEqual(load.compare(data, "pads"), dict(min_delay_change_fs=1, max_delay_change_fs=1,
                                                         max_register_difference_fs=0))
        data["itf_heavy_pads-" + load.tc.CORNERS[0]]["p/D"] = ("y", -7, 20)
        self.assertEqual(load.compare(data, "pads")["max_register_difference_fs"], 17)
        data["itf_heavy_pads-" + load.tc.CORNERS[-1]]["p/D"] = ("y", -7, 20)
        with self.assertRaises(ValueError):
            load.compare(data, "pads")
