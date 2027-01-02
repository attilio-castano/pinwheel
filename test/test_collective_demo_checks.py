"""Proof receipts for one edit. No simulator or local Lean installation needed."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
from subprocess import CompletedProcess
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))

from collective import demo_checks as d
from collective.demo_vote import packed


class Claims(unittest.TestCase):
    case = "import Pinwheel.Program.StreamingUART\nexample : True := by decide +kernel"

    def setUp(self):
        directory = TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.out = Path(directory.name)
        self.checks = d.Checks()

    def test_no_claim_gap(self):
        for text in ("import Missing", "", "import Pinwheel.Program.StreamingUART"):
            with self.assertRaises(RuntimeError):
                d.Checks().add("clock", text)
        self.checks.add("speak", self.case)
        with self.assertRaises(RuntimeError):
            self.checks.write(self.out, {"speak": [], "sensor": {}})
        self.assertFalse((self.out / "Check.lean").exists())

    def receipt(self):
        for _ in range(2):
            self.checks.add("speak", self.case)
        row = self.checks.write(self.out, {"speak": []})
        file = (self.out / "Check.lean").read_text()
        self.assertEqual(row["sections"], 2)
        self.assertEqual(file.count("import "), 1)
        self.assertIn("namespace Replay2", file)
        self.assertFalse(row["checked"])
        return row

    def test_tool_absent(self):
        row = self.receipt()
        with patch.object(d.shutil, "which", return_value=None), self.assertRaisesRegex(RuntimeError, "lean-toolchain"):
            d.prove(self.out, row)

    def check_tool(self, fail=""):
        row = self.receipt()
        expected = (d.ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]

        def run(command, *, cwd, timeout, log_path):
            self.assertIn("--no-cache", command)
            self.assertEqual(cwd, d.ROOT)
            self.assertGreater(timeout, 0)
            version = "0.0.0" if fail == "version" else expected
            if fail == "drift" and log_path.stem == "lean-check":
                (self.out / row["file"]).write_text("")
            text = f"Lean (version {version}, mock)" if "--version" in command else ""
            log_path.write_text(text)
            return CompletedProcess(command, int(fail == log_path.stem), text, "")

        with (patch.object(d.shutil, "which", return_value="/test/lake"),
              patch.object(d, "run_captured", side_effect=run), redirect_stdout(StringIO())):
            return d.prove(self.out, row)

    def test_success(self):
        result = self.check_tool()
        self.assertTrue(result["checked"])
        self.assertIn("Pinwheel/Program/StreamingUART.lean", result["sources"])
        version, build, check = result["commands"]
        self.assertIn("--version", version["command"])
        self.assertIn("--rehash", build["command"])
        self.assertEqual(check["command"][-1], str(self.out / "Check.lean"))

    def test_different_version(self):
        with self.assertRaisesRegex(RuntimeError, "Expected Lean"):
            self.check_tool("version")

    def test_rejected_claim(self):
        with self.assertRaisesRegex(RuntimeError, "lean-check failed"):
            self.check_tool("lean-check")

    def test_changed_claim(self):
        with self.assertRaisesRegex(RuntimeError, "inputs changed"):
            self.check_tool("drift")

    def test_first_contact_at_lsb(self):
        self.assertEqual(packed([3, 1, 2, 0], 2), 0b00100111)
        self.assertEqual(packed([0, 7], 3), 56)
        with self.assertRaises(RuntimeError):
            packed([0, 4], 2)
