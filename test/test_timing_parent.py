"""Check the selected pad mapping, directional constraints and time units with no PDK."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_parent as tp


class Parent(unittest.TestCase):
    def test_projection_clock_is_late_for_hold(self):
        clock = [1904, 1945, 1982, 1775, 1813, 1848]
        data = [1701, 1731, 1760, 1578, 1612, 1645]
        self.assertEqual(tp.arrival(clock, data, 5)["earliest"], [-477150, -594000])
        self.assertEqual(tp.arrival(clock, data, 0)["latest"], [-132000, -247000])
        self.assertEqual(tp.pair("(0.001:0.100:1.000) (0.000:0.002:0.005)"), [1, 100, 1000, 0, 2, 5])
        for bad in ("(0.001:0.100:1.000)", "(0.003:0.002:0.001) (0.000:0.002:0.005)"):
            with self.assertRaises(ValueError):
                tp.pair(bad)

    def test_selected_chains_reject_wrong_block_or_driver(self):
        sdf = '(DESIGN "tt_ihp_wrapper") (TIMESCALE 1ns) (DIVIDER .)\n'
        record = "(0.001:0.002:0.003) (0.004:0.005:0.006)"
        for j, pad in enumerate(tp.PADS):
            source = f"pad_raw[{pad}]"
            for inst, kind, port, out in tp.path(j):
                sdf += f"(INTERCONNECT {source} {inst}.{port} {record})\n"
                sdf += f'  (CELLTYPE "{kind}")\n  (INSTANCE {inst})\n   (ABSOLUTE\n(IOPATH {port} {out} {record})\n   )\n )\n'
                source = inst + "." + out
        projection = tp.trace(sdf.encode())
        self.assertEqual(projection["ui_in[3]"]["pad"], 43)
        self.assertEqual(projection["clk"]["ps"], [12, 24, 36, 48, 60, 72])
        for before, after in (("pad_raw[49]", "pad_raw[48]"), ("block[17]", "block[16]"),
                              (tp.AND, tp.BUF), ("IOPATH A X", "IOPATH B X")):
            with self.assertRaises(ValueError):
                tp.trace(sdf.replace(before, after).encode())

    def test_polarity_and_offset(self):
        base = "set_input_delay -min 0.0 -clock $clocks $all_inputs_wo_clk_rst"
        ports = {k: {"earliest": [-123400, -305600]} for k in tp.ORDER[1:]}
        sdc = tp.constraints(base, ports, "split", 0)
        self.assertEqual(sdc.count("-rise -min -0.123400"), 9)
        self.assertEqual(sdc.count("-fall -min -0.305600"), 9)
        self.assertEqual(tp.constraints(base, ports, "offset", 500000).count("-min 0.194400"), 18)
        self.assertNotIn("[get_ports {clk}]", sdc)
        with self.assertRaises(ValueError):
            tp.constraints(base, ports, "driver", 0)

    def test_mux_driver_pairs_and_trace_binding(self):
        base = ("set_driving_cell -pin X clock\nset_driving_cell -pin X data\n"
                "set_input_delay -min 0.0 -clock $clocks $all_inputs_wo_clk_rst")
        ports = {k: {"earliest": [-123400, -305600]} for k in tp.ORDER[1:]}
        zero = tp.constraints(base, ports, "mux", 0)
        self.assertEqual(zero.count("set_driving_cell -from_pin A"), 2)
        self.assertEqual(zero.count("-fall -min -0.305600"), 9)
        self.assertEqual(zero.count("-rise -min -0.123400"), 9)
        self.assertEqual(tp.constraints(base, ports, "muxstress", 0).count("-min -0.305600"), 18)
        self.assertEqual(tp.constraints(base, ports, "muxoffset", 500000).count("-min 0.194400"), 18)
        with self.assertRaises(ValueError):
            tp.constraints(base, ports, "mux", 500000)
        with self.assertRaises(ValueError):
            tp.checked(ports)

    def test_only_output_minimum_moves(self):
        import timing_output as out
        stock = ("set_output_delay -max $output_delay_value -clock $clocks [all_outputs]\n"
                 "set_output_delay -min 0.2 -clock $clocks [all_outputs]")
        self.assertEqual(out.constraints(stock), stock.replace("-min 0.2", "-min 0.0"))
        with self.assertRaises(ValueError):
            out.constraints(stock + "\n" + stock)
        original = {p: ("ena", 119982, 1000000) for p in out.OUTPUTS | {"x/D"}}
        zero = {p: ("ena", -80018, 1000000) for p in out.OUTPUTS}
        zero["x/D"] = original["x/D"]
        self.assertEqual(out.compare(original, zero), 0)
        for bad in ({"x/D": ("ena", -80018, 1000000)}, {"uo_out[0]": ("ena", -80018, 1200000)}):
            self.assertEqual(out.compare(original, zero | bad), 200000)
        with self.assertRaises(ValueError):
            out.compare(original, zero | {"clk": ("a", 1, 2)})
