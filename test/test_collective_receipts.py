"""Using part of a completed RTL run for a later gate comparison."""
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from collective import receipts


class Reuse(unittest.TestCase):
    def setUp(self):
        tmp = TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.old = self.root / "pilot"
        (self.old/"rtl").mkdir(parents=True)
        self.results = {"short": [{"numbers": [5, 7]}], "full": [{"clocks": 42}]}
        for s, result in self.results.items():
            (self.old/"rtl"/f"{s}.json").write_text(json.dumps(result))
        self.meta = dict(head="test", changes="", board_exercised=False,
                         sources={"core": "a"}, tools={"vvp": "b"}, bridge_sha256="c",
                         suites=list(self.results))
        self.sha = receipts.identity(self.results)
        self.write_meta()

    def write_meta(self):
        data = dict(provenance=self.meta, result_sha256={"rtl": self.sha})
        (self.old/"inputs.json").write_text(json.dumps(self.meta))
        (self.old/"passed.json").write_text(json.dumps(data))

    def read(self, tag="pilot", suite="short", bridge="c", tools="b", rtl="a", sha=None):
        return receipts.previous(self.root, (tag, sha or self.sha), [suite],
                                 bridge, {"vvp": tools}, {"core": rtl})

    def test_subset(self):
        meta, data = self.read()
        self.assertEqual(data, {"short": self.results["short"]})
        self.assertEqual(meta["subset_sha256"], receipts.identity({"short": [{"numbers": (5, 7)}]}))
        self.assertEqual(meta["result_sha256"], self.sha)
        self.assertNotEqual(meta["result_sha256"], meta["subset_sha256"])

    def test_wrong_reference(self):
        for changes in (dict(tag=".."), dict(suite="other"), dict(bridge="x"), dict(tools="y"),
                        dict(rtl="z"), dict(sha="0"*64)):
            with self.subTest(changes=changes), self.assertRaises(RuntimeError):
                self.read(**changes)

    def test_unselected_changed(self):
        (self.old/"rtl"/"full.json").write_text("[]")
        with self.assertRaisesRegex(RuntimeError, "RTL results changed"):
            self.read()

    def test_dirty(self):
        self.meta["changes"] = " M test"
        self.write_meta()
        with self.assertRaisesRegex(RuntimeError, "clean revision"):
            self.read()


if __name__ == "__main__":
    unittest.main()
