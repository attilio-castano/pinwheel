"""Keep stress cases separate and require every primary input launch."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_interface as ti


class Interface(unittest.TestCase):
    def test_min_only(self):
        stock = ("set_input_delay $input_delay_value -clock $clocks $all_inputs_wo_clk_rst\n"
                 "set_output_delay $output_delay_value -clock $clocks [all_outputs]\n"
                 "set_timing_derate -early 0.95\n")
        for profile, value in ti.PROFILES.items():
            stress = ti.constraints(stock, profile)
            self.assertEqual(stress,
                             "set_input_delay -max $input_delay_value -clock $clocks $all_inputs_wo_clk_rst\n"
                             f"set_input_delay -min {value} -clock $clocks $all_inputs_wo_clk_rst\n"
                             "set_output_delay -max $output_delay_value -clock $clocks [all_outputs]\n"
                             "set_output_delay -min 0.2 -clock $clocks [all_outputs]\n"
                             "set_timing_derate -early 0.95\n")
        for edited in (stock + stock, stress, stock.replace("[all_outputs]", "[]")):
            with self.assertRaises(ValueError):
                ti.constraints(edited, "edge")

    def test_launch_inventory(self):
        rows = []
        for mode, slack in (("min", "-0.000020"), ("max", "2.300000")):
            for port in sorted(ti.tg.PORTS):
                rows.append(f"PINWHEEL_COVERAGE_INPUT\t{mode}\t{port}\td/D\t{slack}")
            for i in range(8):
                rows.append(f"PINWHEEL_COVERAGE_INPUT\t{mode}\tuio_in[{i}]\tNONE\tNONE")
        text = "\n".join(rows)
        self.assertEqual(ti.ports(text), {k: ("d/D", -20, 2300000) for k in ti.tg.PORTS})
        for bad in ("\n".join(rows[1:]), "\n".join(rows[:-1]), text + "\n" + rows[0],
                    text.replace("d/D", "NONE"), text.replace("uio_in[2]", "ui_in[2]")):
            with self.assertRaises(ValueError):
                ti.ports(bad)

    def test_only_chosen_noninverting_chains(self):
        import timing_input_cells as cells
        import timing_readback as tr
        counts = {"ui_in[5]": 2}
        first, driver, sink, edits = next(cells.describe(counts))
        self.assertEqual((first, driver, sink), ("ui_in[5]", ("PIN", "ui_in[5]"), "input8"))
        changes = dict(edits=[], chains=counts, removed=[], refill=[],
                       inputs=[dict(e, x=0, y=0, orient="S", distance_nm=0) for e in edits])
        cells.verify(changes, counts)
        for wrong in ({"rst_n": 1}, {"ui_in[5]": 4}, {"ui_in[5]": True}, {"ui_in[4]": 2}, {}):
            with self.assertRaises(ValueError):
                cells.verify(changes, wrong)
        old = "sg13cmos5l_buf_1 input8 (.A(ui_in[5]),\n    .X(net8));"
        new = ("wire pw_stage_5_0; wire pw_stage_5_1;"
               "sg13cmos5l_dlygate4sd3_1 pw_ui_5_0 (.A(ui_in[5]),\n    .X(pw_stage_5_0));"
               "sg13cmos5l_dlygate4sd3_1 pw_ui_5_1 (.A(pw_stage_5_0),\n    .X(pw_stage_5_1));"
               "sg13cmos5l_buf_1 input8 (.A(pw_stage_5_1),\n    .X(net8));")
        tr.netlist(old, new, changes)
        for a, b in (("ui_in[5]", "ui_in[4]"), ("dlygate4sd3", "dlygate4sd1"),
                     (".A(pw_stage_5_1)", ".A(pw_stage_5_0)"), ("pw_ui_5_0 (.A", "pw_ui_5_0 (.X")):
            with self.assertRaises(ValueError):
                tr.netlist(old, new.replace(a, b), changes)
        initial = b"    - ui_in[5] ( PIN ui_in[5] ) ( input8 A ) + USE SIGNAL\n"
        updated = tr.input_splits({first: initial}, counts)
        self.assertEqual(updated[first], {driver, ("pw_ui_5_0", "A")})
        self.assertEqual(updated["pw_stage_5_1"], {("pw_ui_5_1", "X"), ("input8", "A")})
        with self.assertRaises(ValueError):
            tr.input_splits({first: initial.replace(b"input8", b"input7")}, counts)

    def test_follow_up_preserves_all_earlier_edits(self):
        import json
        import tempfile
        import timing_detour as td
        import timing_input_cells as cells
        old = {"edits": [{"pin": "x/D", "kind": "buf_1"}], "moves": [], "removed": ["i"], "refill": [1]}
        plan = {"extra": {"y/D": "buf_1"}, "chains": {"ui_in[0]": 1}}
        stage = next(cells.describe(plan["chains"]))[-1][0]
        new = dict(old, edits=[*old["edits"], {"pin": "y/D", "kind": "buf_1"}],
                   inputs=[dict(stage, x=1, y=2, orient="S", distance_nm=3)], removed=["i", "j"], refill=[1, 2])
        with tempfile.TemporaryDirectory() as tmp:
            a, b = (Path(tmp) / k for k in ("a", "b"))
            for folder, data in ((a, old), (b, new)):
                (folder / "route").mkdir(parents=True)
                (folder / "route/edits.json").write_text(json.dumps(data))
            td.check_insertion(a, b, plan)
            for bad in ({"edits": old["edits"]}, {"edits": list(reversed(new["edits"]))},
                        {"removed": []}, {"refill": [2, 1]}, {"moves": ["changed"]}, {"inputs": []}):
                (b / "route/edits.json").write_text(json.dumps(dict(new, **bad)))
                with self.assertRaises(ValueError):
                    td.check_insertion(a, b, plan)
