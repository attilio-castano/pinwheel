"""Staging must preserve the scientific plan and independent probe edits."""
from pathlib import Path
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from streaming_8x4_tt_rehearsal import digest
from streaming_tt_signoff import write
import timing_interface as interface
import timing_measure as measure
import timing_transitions as transitions


class DerivedInputs(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        root = Path(tmp.name).resolve()
        self.source = root / "source"
        self.out = root / "new"
        self.out.mkdir()
        inputs = self.source / "inputs"
        inputs.mkdir(parents=True)
        (inputs / "alternate.tcl").write_text(measure.probe())
        for name in ("MIN.spef", "archive-MIN.spef"):
            (inputs / name).write_bytes(b"same input")
        self.plan = dict(inputs={"/work/" + p.name: digest(p) for p in inputs.iterdir()},
                         tasks=[dict(name="stock-MIN"), dict(name="frozen-MIN")])
        self.plan["inputs"]["/nix/store/worker.tcl"] = "a" * 64
        write(inputs / "plan.json", self.plan)

    def test_transition_changes_only_probe_and_tasks(self):
        plan, sha = transitions.stage(self.out, self.source, {"stock-MIN"}, "MIN")
        expected = self.plan["inputs"].copy()
        probe = self.out / "inputs/alternate.tcl"
        self.assertEqual(probe.read_text(), transitions.probe())
        self.assertEqual((self.source / "inputs/alternate.tcl").read_text(), measure.probe())
        expected["/work/alternate.tcl"] = digest(probe)
        self.assertEqual(plan, dict(inputs=expected, tasks=[dict(name="stock-MIN")]))
        self.assertEqual(measure.validate_inputs(self.out, sha), plan)
        (self.out / "inputs/archive-MIN.spef").write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            measure.validate_inputs(self.out, sha)
        self.assertEqual((self.out / "inputs/MIN.spef").read_bytes(), b"same input")
        self.assertEqual((self.source / "inputs/archive-MIN.spef").read_bytes(), b"same input")

    def test_corrupt_declared_input_stops_both_derivatives_before_plan(self):
        (self.source / "inputs/archive-MIN.spef").write_bytes(b"other")
        for kind in ("interface", "transitions"):
            with self.subTest(kind=kind):
                attempt = self.out / kind
                attempt.mkdir()
                with self.assertRaisesRegex(ValueError, "SHA-256"):
                    if kind == "interface":
                        interface.stage_inputs(attempt, self.source, self.plan)
                    else:
                        transitions.stage(attempt, self.source, {"stock-MIN"}, "MIN")
                self.assertFalse((attempt / "inputs/plan.json").exists())
