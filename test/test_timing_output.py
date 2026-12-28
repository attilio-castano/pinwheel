"""Controls for the output-only experiment on the 12 timed AND gates."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_output as out
import timing_output_cells as cells
import timing_readback as tb


class Output(unittest.TestCase):
    def test_uniform_depth_accounts_for_different_critical_outputs(self):
        data = {pin: ("ena", 50000, 2100000) for pin in out.OUTPUTS}
        data["uio_oe[1]"] = "ena", -105000, 3500000
        data["uo_out[4]"] = "rst_n", 300000, 1250000
        data["s/D"] = "q/Q", -110000, 500000
        matrix = out.bank({"a": data})
        self.assertEqual(matrix["a"]["outputs"], ("bank", -105000, 1250000))
        self.assertEqual(out.tc.margins(matrix, "outputs", out.GUARD), (130000, 1225000))
        self.assertRaises(KeyError, out.bank, {"a": {"uo_out[5]": ("ena", 0, 0)}})

    def test_exact_pins_and_depth(self):
        self.assertEqual(out.OUTPUTS, set(cells.OUTPUTS))
        initial = {}
        for port, gate, rows in cells.describe(2):
            self.assertEqual(len(rows), 2)
            initial[port] = f"    - {port} ( PIN {port} ) ( {gate} X ) + USE SIGNAL\n".encode()
        expected = tb.output_splits(initial, 2)
        self.assertEqual(len(expected), 36)
        self.assertEqual(expected["pw_out_net_0_0"], {("_45_", "X"), ("pw_output_0_0", "A")})
        self.assertEqual(expected["pw_out_net_0_1"], {("pw_output_0_0", "X"), ("pw_output_0_1", "A")})
        self.assertEqual(expected["uo_out[5]"], {("pw_output_11_1", "X"), ("PIN", "uo_out[5]")})
        for depth in (True, 3, -1):
            with self.assertRaises(ValueError):
                list(cells.describe(depth))
        with self.assertRaises(ValueError):
            tb.output_splits(initial | {"uio_oe[0]": initial["uio_out[0]"]}, 1)
        with self.assertRaises(ValueError):
            tb.output_splits(initial | {"pw_out_net_1_0": b"old"}, 1)

    def test_preserve_every_output_control(self):
        for depth in (1, 2):
            old, new = "", ""
            edits = dict(edits=[], outputs=[], removed=[], refill=[], output_depth=depth)
            for port, gate, rows in cells.describe(depth):
                original = f"sg13cmos5l_and3_1 {gate} (.X({port}),\n    .A(a),\n    .B(b),\n    .C(c));"
                old += original
                new += original.replace(port, rows[0]["branch"])
                for index, row in enumerate(rows):
                    edits["outputs"].append(dict(row, x=0, y=0, orient="N", distance_nm=1))
                    sink = rows[index + 1]["branch"] if index + 1 < depth else port
                    source = row["branch"]
                    new += f"wire {source};sg13cmos5l_{row['kind']} {row['instance']} (.A({source}),\n    .X({sink}));"
            cells.verify(edits, depth)
            tb.netlist(old, new, edits)
            for a, b in ((".A(a)", ".A(b)"), ("dlygate4sd3", "dlygate4sd1"),
                         ("uo_out[0]", "uo_out[1]"), ("pw_out_net_1_0", "pw_out_net_2_0")):
                with self.assertRaises(ValueError):
                    tb.netlist(old, new.replace(a, b), edits)
            with self.assertRaises(ValueError):
                cells.verify(edits, 3 - depth)
