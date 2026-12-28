"""Reject an unrelated reset or unit change in the pre-route experiment."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_reset as tr

KINDS = ["dlygate4sd3_1", "buf_1"]
RAW = """*C_UNIT 1 PF
*R_UNIT 1 OHM
*NAME_MAP
*6 input2
*PORTS
rst_n I
*D_NET *5 0.001
*CONN
*P rst_n I
*I *6:A I *D sg13cmos5l_buf_1
*CAP
1 *6:A 0.001
2 *22:Y *6:A 0.00005
*END
*D_NET *7 0.004
*CONN
*I *6:X O *D sg13cmos5l_buf_1
*CAP
1 *6:X 0.004
*END
"""


class Reset(unittest.TestCase):
    def test_keep_the_original_drive_and_coupling_peer(self):
        text = tr.spef(RAW, KINDS, 0.001, 13)
        self.assertIn("*I *1000000:A I *D sg13cmos5l_dlygate4sd3_1", text)
        self.assertIn("*22:Y *1000000:A 0.00005", text)
        self.assertIn("*6:X 0.004", text)
        self.assertIn("*1000000:X *1000001:A 13", text)
        self.assertIn("*1000001:X *6:A 13", text)
        self.assertEqual(text.count("*D_NET "), 4)
        for bad in (RAW.replace("1 PF", "1 FF"), RAW.replace("rst_n", "ena"),
                    RAW.replace("input2", "wrong"), RAW.replace("*PORTS", "*1000000 old\n*PORTS")):
            with self.assertRaises(ValueError):
                tr.spef(bad, KINDS, 0.001, 13)

    def test_only_the_named_buffer_input_changes(self):
        orig = "sg13cmos5l_buf_1 input2 (.A(rst_n),\n    .X(net2));"
        after = tr.netlist(orig, KINDS)
        self.assertEqual(after.count(".A(rst_n)"), 1)
        self.assertIn("input2 (.A(trial_reset_wire_1)", after)
        self.assertEqual(after.count(".X(net2)"), 1)
        with self.assertRaises(ValueError):
            tr.netlist(after, KINDS)
        with self.assertRaises(ValueError):
            tr.netlist(orig + orig, KINDS)
