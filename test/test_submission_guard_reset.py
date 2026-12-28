"""Portable checks for the electrical reset screen. No device model or simulator is needed."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_guard_reset as reset

BODY = """*CONN
*I *10:L_HI O *D sg13cmos5l_tiehi
*I *11:RESET_B I *D sg13cmos5l_dfrbpq_1
*I *12:RESET_B I *D sg13cmos5l_dfrbpq_1
*CAP
1 *10:L_HI 0
2 *11:RESET_B 0.001
3 *12:RESET_B 0.002
4 *1:2 0.003
5 *2:8 *1:2 0.004
6 *12:RESET_B *3:6 0.005
*RES
1 *1:2 *10:L_HI 10
2 *11:RESET_B *1:2 20
3 *1:2 *12:RESET_B 30
"""


class ResetTests(unittest.TestCase):
    @staticmethod
    def tree(body=BODY, expected=("driver", {"left", "right"})):
        return reset.network("net123", 0.015, body, {"10": "driver", "11": "left", "12": "right"}, expected)

    def test_all_remote_plates_and_the_downstream_moment(self):
        tree = self.tree()
        row = tree["summary"]
        self.assertEqual(row["max_ohm"], 40)
        self.assertAlmostEqual(row["load_pf"], 0.015 + 2 * reset.PIN_PF)
        self.assertAlmostEqual(row["elmore_ps"], 10 * row["load_pf"] + 30 * (0.007 + reset.PIN_PF))
        self.assertAlmostEqual(row["coupling_pf"], 0.009)
        deck = reset.deck(tree, "ss", "library")["circuit.cir"]
        self.assertEqual(deck.count(reset.DFF), 2)
        self.assertEqual(deck.count(reset.TIE), 1)
        self.assertIn(".temp 125", deck)
        self.assertIn("PWL(0 0 10n 1.08)", deck)
        self.assertIn(" 0 0.007p", deck)
        self.assertNotIn(str(reset.PIN_PF), deck)

    def test_bad_terminal_or_tree_has_no_model(self):
        for expected in (("different", {"left", "right"}), ("driver", {"left"})):
            with self.assertRaises(ValueError):
                self.tree(expected=expected)
        for before, after in (("0.005", "nan"), ("0.004", "0.0041"), ("*2:8", "*10:L_HI"),
                              ("*3:6", "*1:2"), ("2 *11:RESET_B 0.001", "2 *12:RESET_B 0.001"),
                              ("*1:2 *12:RESET_B 30", "*1:2 *12:RESET_B -30"),
                              ("3 *1:2 *12:RESET_B 30", "3 *1:2 *11:RESET_B 30"),
                              (" O *D", " I *D"), ("*12:RESET_B I", "*11:RESET_B I")):
            with self.subTest(before=before), self.assertRaises(ValueError):
                self.tree(BODY.replace(before, after))

    def test_every_clock_and_pin_is_checked(self):
        rows = []
        for i in range(4501):
            t = i / 50
            v = min(t / 10, 1)
            clk = int(t >= 20.05 and (t - 20.05) % 20 < 10)
            d = int(35.05 < t < 55.05 or t > 75.05)
            q = int(40.5 < t < 60.5 or t > 80.5)
            rows.append([t * 1e-9, v, clk, d, v, v, v, q, q])
        result = reset.samples(rows, 2, 1)
        self.assertEqual(result["captures"], 8)
        self.assertAlmostEqual(result["settled90_ns"], 9.)
        for index in (1, 2, 3, 4, 5, 6, 7, 8):
            sample = (40 if index == 3 else 45) * 50
            rows[sample][index] = 0
            with self.subTest(index=index), self.assertRaises(ValueError):
                reset.samples(rows, 2, 1)
            rows[sample][index] = 1
        for subset in (rows[1:], rows[:-1], rows[:3000] + rows[3001:], rows + rows[-1:]):
            with self.assertRaises(ValueError):
                reset.samples(subset, 2, 1)
