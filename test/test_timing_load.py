"""Cross-check the archived return load projection and its controls."""
from decimal import Decimal
from pathlib import Path
import sys
import unittest
from unittest.mock import call, patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_load as load


class Load(unittest.TestCase):
    def test_load_replay_preserves_the_requested_launch_advance(self):
        windows = {p: {"latest": [3900000, 3700000]} for p in load.tp.ORDER[1:]}
        prediction = {"forecasts": {"stress": {"ports": {"slow": windows}}}}
        args = ("output", "resistance", "assets", "trial", "workdir", "deps")
        source = ("work", "host", *args[:4])
        with (patch.object(load, "verified_inputs", return_value=("work", "host", Path("pads"))),
              patch.object(load, "read_json", return_value=prediction),
              patch.object(load, "challenge") as run):
            load.experiment(*args)
            self.assertEqual(run.call_args_list, [call(*source, "workdir", "deps", None, 0, rate=5)])
            run.reset_mock()
            load.experiment(*args, "baseline", 100000, rate=6)
            self.assertEqual(run.call_args_list, [
                call(*source, "baseline", None, rate=6),
                call(*source, "workdir", "deps", "baseline", 100000, rate=6)])
            for aligned, advance in ((None, 1), ("baseline", 0), ("baseline", -1), ("baseline", 100001)):
                with self.assertRaises(ValueError):
                    load.experiment(*args, aligned, advance)
            self.assertEqual(run.call_count, 3)  # The late miss still reopens its baseline.

    def test_macro_derate_preserves_the_stock_case_and_launch_constraints(self):
        source = dict(tasks=[dict(name=n, env=dict(TIME_DERATING_CONSTRAINT="5", _SDC_IN=n, CLOCK_PERIOD="20.0"))
                             for n in ("light", "heavy")])
        changed = load.derate(source, 6)
        self.assertEqual(source, load.derate(source, 5))
        self.assertNotEqual(source, changed)
        for row in changed["tasks"]:
            self.assertEqual(row["env"], dict(TIME_DERATING_CONSTRAINT="6", _SDC_IN=row["name"], CLOCK_PERIOD="20.0"))
        for plan, rate in ((changed, 5), (source, 0), (source, 6.0)):
            with self.assertRaises(ValueError):
                load.derate(plan, rate)

    def test_shift_only_data_and_reset_at_both_polarities(self):
        lines = [f"set_input_delay -{edge} -min -0.404950 -clock $clocks [get_ports {{{pin}}}]"
                 for pin in load.tp.ORDER[1:] for edge in ("rise", "fall")]
        unchanged = "set_input_delay -min 0.0 -clock $clocks [get_ports {ena}]\nset_output_delay -min 0.0"
        original = "\n".join([*lines, unchanged])
        self.assertEqual(load.advance(original, 100000), original.replace("-0.404950", "-0.504950"))
        for bad in (original.replace("ui_in[0]", "ena"), original.replace("fall", "rise"),
                    original.replace(lines[2], ""), original + "\n" + lines[-1]):
            with self.assertRaises(ValueError):
                load.advance(bad, 100000)
        with self.assertRaises(ValueError):
            load.advance(original, 0)

    def test_competing_internal_winner_and_independent_launch_checks(self):
        ports = {p: ("a/D", 60, 900) for p in load.tg.PORTS}
        shifted = {p: (k, h if p == "ena" else h - 100, s) for p, (k, h, s) in ports.items()}
        a = {"a/D": ("reg/Q", 25, 200), "b/D": ("rst_n", 100, 400)}
        b = {"a/D": ("rst_n", -40, 200), "b/D": ("rst_n", 0, 400)}
        def compare(after=b, observed=shifted):
            return load.shift_error(a, after, ports, observed, 100, -40)
        self.assertEqual(compare(), 0)
        for row in (("rst_n", 20, 400), ("rst_n", -20, 400), ("rst_n", 0, 390)):
            self.assertGreater(compare({**b, "b/D": row}), 5)
        self.assertGreater(compare(observed={**shifted, "ena": ("a/D", -40, 900)}), 5)
        self.assertGreater(compare(observed=ports), 5)

    def test_slot_profile_charges_reset_and_preserves_late_constraint(self):
        import timing_slots as slots
        base = slots.benchmark()[slots.SELECTED]
        windows = {pvt: {pin: {"earliest": [x], "latest": [y]}
                         for (test, pin), (x, y, *_rest) in base.items() if pvt == test} for pvt in load.tc.PVT}
        control = load.slot_profile(windows, "row", 100000, 0)
        fast = load.tc.PVT[0]
        self.assertEqual(load.input_advances(control, "MUX-MIN-" + fast + ".sdc", 0)["rst_n"], 103100)
        across = load.slot_profile(windows, "all", 100000, 250000)
        mixed = load.input_advances(across, "MUX-MIN-" + fast, 0)
        self.assertEqual(mixed["rst_n"], -3900)
        self.assertGreater(mixed["ui_in[2]"], 0)
        self.assertLessEqual(max(across["latest_fs"].values()), 4000000)
        with self.assertRaises(ValueError):
            load.slot_profile(windows, "all", 100000, 2297451)
        windows[fast]["rst_n"]["earliest"][0] -= 1
        with self.assertRaises(ValueError):
            load.slot_profile(windows, "row", 100000, 0)

    def test_individual_launch_offsets_move_both_edges_once(self):
        import timing_slots as slots
        base = slots.benchmark()[slots.SELECTED]
        windows = {pvt: {pin: {"earliest": [x], "latest": [y]}
                         for (test, pin), (x, y, *_rest) in base.items() if pvt == test} for pvt in load.tc.PVT}
        offsets = load.by_input([138000, 0, 0, 70000, 0, 0, 0, 0, 41000])
        self.assertEqual({p: v for p, v in offsets.items() if v},
                         {"rst_n": 138000, "ui_in[2]": 70000, "ui_in[7]": 41000})
        start = load.slot_profile(windows, "all", 100000, 0)
        shifted = load.slot_profile(windows, "all", 100000, offsets)
        self.assertEqual(shifted["offset_fs"], offsets)
        for pvt, pin in base:
            self.assertEqual(start["advances_fs"][pvt][pin] - shifted["advances_fs"][pvt][pin], offsets[pin])
            key = pvt + "-" + pin
            self.assertEqual(shifted["latest_fs"][key] - start["latest_fs"][key], offsets[pin])
        for bad in ({"rst_n": 1}, {**offsets, "clk": 0}, {**offsets, "rst_n": True},
                    {**offsets, "ui_in[5]": 2297451}):
            with self.assertRaises(ValueError):
                load.slot_profile(windows, "all", 100000, bad)
        with self.assertRaises(ValueError):
            load.by_input([0] * 8)

    def test_signed_changes_bound_both_old_and_new_winners(self):
        change = dict.fromkeys(load.tp.ORDER[1:], 0)
        change.update({"rst_n": -30, "ui_in[0]": 10})
        ports = {p: ("a/D", 60, 900) for p in load.tg.PORTS}
        shifted = {p: (k, h - change.get(p, 0), s) for p, (k, h, s) in ports.items()}
        before = {"a/D": ("rst_n", 60, 400)}
        def error(new):
            return load.shift_error(before, {"a/D": new}, ports, shifted, change, 50)
        self.assertEqual(error(("ui_in[0]", 50, 400)), 0)
        self.assertGreater(error(("rst_n", 50, 400)), 5)
        self.assertGreater(error(("reg/Q", 50, 400)), 5)
        with self.assertRaises(ValueError):
            load.deltas({**change, "ena": 5})

    def test_uniform_and_signed_global_predictions_require_a_witness(self):
        pvt = load.tc.PVT[0]
        key = "base_heavy_muxpads-MIN-" + pvt
        advance = dict.fromkeys(load.tp.ORDER[1:], -70)
        profile = {"advances_fs": {pvt: advance}}
        ports = {p: ("a/D", 120, 200) for p in load.tg.PORTS}
        ports["rst_n"] = ("a/D", 60, 200)
        points = {"a/D": ("rst_n", 60, 200)}
        with (patch.object(Path, "read_text", return_value="test"),
              patch.object(load.ti, "ports", return_value=ports),
              patch.object(load.tc, "read_case", return_value=points)):
            self.assertEqual(load.forecast(Path("logs"), [key], 100), {key: -40})
            with self.assertRaises(ValueError):
                load.forecast(Path("logs"), [key], 100, profile)
            points["b/D"] = ("reg/Q", 50, 200)
            self.assertEqual(load.forecast(Path("logs"), [key], 100, profile), {key: 50})
            advance["rst_n"] = 25
            self.assertEqual(load.forecast(Path("logs"), [key], 100, profile), {key: 35})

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
