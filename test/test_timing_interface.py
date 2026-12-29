"""Keep stress cases separate and require every primary input launch."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_interface as ti
from timing_staging import copy_input


class Interface(unittest.TestCase):
    def test_staged_parasitics_are_independent_and_never_overwritten(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder).resolve()
            for ext in (".spef", ".sdc"):
                src, dst = (root / (name + ext) for name in ("original", "staged"))
                src.write_bytes(b"input" * 10000)
                copy_input(src, dst, ti.digest(src))
                self.assertFalse(dst.samefile(src))
                self.assertEqual(dst.read_bytes(), src.read_bytes())
                dst.write_bytes(b"new")
                self.assertEqual(src.read_bytes(), b"input" * 10000)
                with self.assertRaisesRegex(ValueError, "existing input"):
                    copy_input(src, dst, ti.digest(src))
                self.assertEqual(dst.read_bytes(), b"new")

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

    def test_extend_only_measured_data_and_reset_chains(self):
        import timing_input_cells as cells
        import timing_readback as tr
        counts = {"ui_in[1]": 3}
        extra = {"ui_in[1]": [cells.KIND] * 2, "rst_n": [cells.KIND, cells.SHORT]}
        data, reset = list(cells.describe(counts, extra))
        self.assertEqual(data[:3], ("net11210", ("hold11210", "X"), "input4"))
        self.assertEqual(reset[:3], ("rst_n", ("PIN", "rst_n"), "input2"))
        self.assertEqual(data[-1][3]["source"], "pw_stage_1_2")
        self.assertEqual(len(data[-1]), 5)
        self.assertEqual(reset[-1][1]["source"], "pw_rst_stage_0")
        alternative = {"rst_n": [cells.KIND, cells.BUFFER]}
        self.assertEqual(next(cells.describe({}, alternative))[-1][1]["kind"], cells.BUFFER)
        for bad in ({"clk": [cells.KIND]}, {"rst_n": [cells.SHORT]}, {"rst_n": [cells.KIND] * 2},
                    {"rst_n": [cells.BUFFER, cells.KIND]}, {"ui_in[1]": [cells.BUFFER]},
                    {"ui_in[1]": [cells.SHORT]}, {"ui_in[2]": [cells.KIND]}, {"ui_in[1]": []}):
            with self.assertRaises(ValueError):
                list(cells.describe(counts, bad))
        before = {"net11210": b"    - net11210 ( hold11210 X ) ( input4 A ) + USE SIGNAL\n",
                  "rst_n": b"    - rst_n ( PIN rst_n ) ( input2 A ) + USE SIGNAL\n"}
        changes = tr.input_splits(before, counts, extra)
        self.assertEqual(changes["pw_rst_stage_1"], {("pw_rst_1", "X"), ("input2", "A")})
        self.assertEqual(changes["pw_stage_1_4"], {("pw_ui_1_4", "X"), ("input4", "A")})
        self.assertEqual(changes["pw_stage_1_2"], {("pw_ui_1_2", "X"), ("pw_ui_1_3", "A")})
        with self.assertRaises(ValueError):
            tr.input_splits(before | {"pw_rst_stage_1": b"old"}, counts, extra)

    def test_reset_direction_and_stage_identity(self):
        import timing_readback as tr
        extra = {"rst_n": ["dlygate4sd3_1", "dlygate4sd1_1"]}
        changes = dict(edits=[], extension=extra, removed=[], refill=[],
                       inputs=next(tr.inputs.describe({}, extra))[-1])
        old = "sg13cmos5l_buf_1 input2 (.A(rst_n),\n    .X(net2));"
        new = ("wire pw_rst_stage_0; wire pw_rst_stage_1;"
               "sg13cmos5l_dlygate4sd3_1 pw_rst_0 (.A(rst_n),\n    .X(pw_rst_stage_0));"
               "sg13cmos5l_dlygate4sd1_1 pw_rst_1 (.A(pw_rst_stage_0),\n    .X(pw_rst_stage_1));"
               "sg13cmos5l_buf_1 input2 (.A(pw_rst_stage_1),\n    .X(net2));")
        tr.netlist(old, new, changes)
        for a, b in ((".A(rst_n)", ".A(ena)"), ("dlygate4sd1", "dlygate4sd3"),
                     (".A(pw_rst_stage_1)", ".A(pw_rst_stage_0)")):
            with self.assertRaises(ValueError):
                tr.netlist(old, new.replace(a, b), changes)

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
