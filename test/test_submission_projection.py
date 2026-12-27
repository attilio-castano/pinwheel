"""Guard the two proof obligations on the smaller stock state space."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_projection as projection


class ProjectionTests(unittest.TestCase):
    def test_only_scalarized_labels_change(self):
        for old, new in [(("a[3]", 0), ("a", 3)), (("a", 3), ("a", 3)),
                         (("b[4]", 2), ("b[4]", 2)), (("bus[1][7]", 0), ("bus[1]", 7))]:
            self.assertEqual(projection.bit_label(old), new)

    def test_reset_states_are_independent_and_next_state_must_be_related(self):
        for side, initial in [("spec", "x"), ("impl", "y")]:
            text = projection.wrapper(side, [0] * 12, "init")
            self.assertIn("state = " + initial + ";", text)
            self.assertIn(".rst_n(rst_n && !ena)", text)
            self.assertIn("clocking_ok", text)
            if side == "spec":
                self.assertIn("nxt[5796:5794] <= 3'd4", text)
                self.assertIn("nxt[6026:5830] == 0", text)
                self.assertIn("nxt[6038:6027] ==", text)
                self.assertIn("assign impl_ok = 1'b1;", text)
            else:
                self.assertIn("assign spec_ok = 1'b1;", text)

    def test_low_shift_control_weakens_both_ends_of_only_one_relation(self):
        copies = list(range(12))
        step = projection.wrapper("spec", copies, "step")
        control = projection.wrapper("spec", copies, "control")
        self.assertIn(".rst_n(rst_n)", step)
        self.assertIn("197'b0, x[5829:5797]", step)
        self.assertIn("x[11], x[10]", step)
        self.assertEqual(step.replace("197'b0", "196'b0, x[5830]").replace("6026:5830", "6026:5831"), control)
        self.assertEqual(projection.wrapper("impl", copies, "step"), projection.wrapper("impl", copies, "control"))
        self.assertIn("5'b1 << phase", projection.wrapper("impl", copies, "step"))
        for malformed in (copies[1:], [5794] * 12, [-1] * 12):
            with self.assertRaises(ValueError):
                projection.wrapper("spec", malformed, "step")

    def test_require_the_terminal_pinned_synthesis_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp)
            for mode, status in (("stock", "pass"), ("synthesis-only", "incomplete")):
                projection.write(path / "execution.json", dict(mode=mode, status=status))
                with self.assertRaisesRegex(ValueError, "Wrong stock build"):
                    projection.check_build(path)


if __name__ == "__main__":
    unittest.main()
