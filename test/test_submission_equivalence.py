"""Fail closed on register pairing, Boolean coverage and solver verdicts."""
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_equivalence as eq


class EquivalenceTests(unittest.TestCase):
    def test_common_aliases_must_supply_a_complete_bijection(self):
        a, b, c = ("a", 0), ("b", 1), ("c", 0)
        rtl = {0: [a, c], 1: [b]}
        self.assertEqual(eq.pair(rtl, {2: [b], 3: [c, a]}), [(a, 0, 3), (b, 1, 2)])
        for gates in ({2: [a]}, {2: [a], 3: []}, {2: [a, b], 3: [b]}, {2: [a], 3: [c]}):
            with self.assertRaises(ValueError):
                eq.pair(rtl, gates)
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            eq.pair({0: [a], 1: [a, b]}, {2: [a], 3: [b]})

    def test_rtl_cut_uses_one_shared_clock_and_preserves_bit_order(self):
        ports = {k: dict(bits=list(range(width)), direction="input" if k in eq.IN else "output")
                 for k, width in (eq.IN | eq.OUT).items()}
        module = dict(attributes={}, ports=ports,
                      netnames={"words": dict(hide_name=0, bits=[10, 11], offset=3)})
        with patch.object(eq, "BITS", 2):
            for clock, polarity, q in [([1], "1", [10, 11]), ([0], "0", [10, 11]), ([0], "1", [10, 10])]:
                module["cells"] = {"ff": dict(type="$dff", parameters={"CLK_POLARITY": polarity},
                                              connections=dict(Q=q, D=[30, 31], CLK=clock))}
                with self.assertRaises(ValueError):
                    eq.cut(module, False, width_expected=2)
            module["cells"] = {"ff": dict(type="$dff", parameters={"CLK_POLARITY": "1"},
                                          connections=dict(Q=[10, 11], D=[30, 31], CLK=[0]))}
            state, aliases = eq.cut(module, False, width_expected=2)
        self.assertEqual(aliases, {10: [("words", 3)], 11: [("words", 4)]})
        with self.assertRaises(ValueError):
            eq.expose(module, state, [10, 10])
        eq.expose(module, state, [11, 10])
        self.assertEqual(ports["present"]["bits"], [11, 10])
        self.assertEqual(ports["next"]["bits"], [31, 30])
        self.assertEqual(ports["resetpins"]["bits"], ["1", "1"])

    def test_primitive_is_positive_edge_and_active_low_clear(self):
        sample = ('  cell (sg13cmos5l_dfrbpq_1) {\n pin (Q) { direction : "output"; function : "IQ"; }\n'
                  ' ff (IQ,IQN) { clear : "!RESET_B"; clocked_on : "CLK"; next_state : "D"; }\n}\n')
        with tempfile.TemporaryDirectory() as tmp:
            lib = Path(tmp) / "cells.lib"
            lib.write_text(sample)
            eq.check_ff(lib)
            for old, new in [('!RESET_B', 'RESET_B'), ('"CLK"', '"!CLK"'), ('"IQ"', '"IQN"'), ('"D"', '"!D"')]:
                lib.write_text(sample.replace(old, new))
                with self.assertRaises(ValueError):
                    eq.check_ff(lib)

    def test_initialize_expected_state_uses_named_bits_and_real_pin_values(self):
        rows = [dict(index=i, alias=list(k)) for i, k in enumerate(eq.INITIAL)]
        with patch.object(eq, "BITS", len(rows)):
            text = eq.reset_top("gate", list(reversed(rows)))
            self.assertIn("clockpins == {7{clk}}", text)
            self.assertEqual(text.count(" = defaults;"), 5)
            self.assertIn("expected[5] = ui_in[0];", text)
            self.assertIn("expected[6] = ui_in[1];", text)
            for wrong in (rows[:-1], rows[:-1] + [rows[0]], rows[:-1] + [dict(index=6, alias=["other", 1])]):
                with self.assertRaises(ValueError):
                    eq.reset_top("gate", wrong)

    def test_initialization_requires_proof_and_counterexample_in_order(self):
        proof = "SAT proof finished - no model found: SUCCESS!\n"
        bad = "SAT proof finished - model found: FAIL!\n"
        eq.reset_verdict(proof + bad)
        for log in (proof, bad, bad + proof, proof + proof, proof + bad + proof, proof + "timeout"):
            with self.assertRaises(ValueError):
                eq.reset_verdict(log)

    def test_all_ports_and_fanin_must_be_present(self):
        text = ("\n.model gate\n.inputs clk present\n.outputs led next clockpins resetpins\n"
                ".names present led\n1 1\n.names present next\n1 1\n.names clk clockpins\n1 1\n"
                ".names resetpins\n1\n.end\n")
        with patch.object(eq, "BITS", 1), patch.object(eq, "IN", {"clk": 1}), patch.object(eq, "OUT", {"led": 1}):
            eq.check_blif(text, "gate")
            for old, new in [(".names present led", ".names missing led"), ("led next", "next next"),
                             (".names resetpins", ".blackbox resetpins"), (".names clk", ".names $undef"),
                             (".names present next", ".names present led"), ("clockpins resetpins", "resetpins")]:
                with self.assertRaises(ValueError):
                    eq.check_blif(text.replace(old, new), "gate")

    def test_require_positive_proof_and_each_distinct_negative_control(self):
        success = "Networks are equivalent.  Time =     1.75 sec\n"
        fail = "Networks are NOT EQUIVALENT.\nVerification failed for at least 1 outputs:  next[0]\n"
        eq.verdict(success)
        eq.verdict(fail, "next")
        for log in ("", "Timeout\n", fail, success + fail, "Warning: Constant-0 drivers added\n" + success):
            with self.assertRaises(ValueError):
                eq.verdict(log)
        for log in (success, fail, fail.replace("NOT EQUIVALENT", "undecided")):
            with self.assertRaises(ValueError):
                eq.verdict(log, "resetpins")
        text = ".names driver next[0]\n1 1\n"
        self.assertEqual(eq.invert_terminal(text, "next"), ".names driver next[0]\n0 1\n")
        for data in (text + text, text.replace("driver", "driver second")):
            with self.assertRaises(ValueError):
                eq.invert_terminal(data, "next")


if __name__ == "__main__":
    unittest.main()
