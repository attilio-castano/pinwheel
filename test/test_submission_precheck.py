"""Portable negative controls for the TTIHP27a local and hosted reports."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch
from xml.etree import ElementTree as ET

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_precheck as tt


class PrecheckTests(unittest.TestCase):
    SOURCE = '''def main():
    checks = [
        {"name": "Magic", "techs": list(tech_lef)},
        {"name": "IHP", "techs": ["ihp-sg13cmos5l"]},
        {"name": "any"},
    ]
'''

    def test_read_technology_filter_without_executing_it(self):
        self.assertEqual(tt.selected_checks(self.SOURCE, 'tech_lef = {"sky130A": "abc"}'), ["IHP", "any"])
        self.assertEqual(tt.selected_checks(self.SOURCE, 'tech_lef = {"ihp-sg13cmos5l": "x"}'),
                         ["Magic", "IHP", "any"])
        for changed in ("tech_lef = get_data()", "tech_lef = {}\ntech_lef = {'x': 'y'}"):
            with self.assertRaises(ValueError):
                tt.selected_checks(self.SOURCE, changed)
        with self.assertRaises(ValueError):
            tt.selected_checks(self.SOURCE.replace("list(tech_lef)", "list(other)"), 'tech_lef = {"x":"y"}')

    def test_deck_must_match_top_rules_and_absence_of_markers(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "deck.xml"
            data = (f"<report-database><top-cell>{tt.TOP}</top-cell>"
                    "<generator>drc: script='tech-files/check.drc'</generator>"
                    "<categories><category><name>NW.b</name></category></categories>"
                    "<items/></report-database>")
            expected = hashlib.sha256(b"NW.b").hexdigest()
            path.write_text(data)
            self.assertEqual(tt.read_deck(path, "check.drc", expected)["markers"], 0)
            for before, after in ((tt.TOP, "other"), ("check.drc", "bad.drc"), ("NW.b", "NW.a"),
                                  ("<items/>", "<items><item/></items>"), ("<items/>", "")):
                path.write_text(data.replace(before, after))
                with self.assertRaises(ValueError):
                    tt.read_deck(path, "check.drc", expected)

    def test_xml_cannot_drop_skip_or_substitute_checks(self):
        with tempfile.TemporaryDirectory() as root:
            path = Path(root) / "results.xml"
            tests = ET.Element("testsuites")
            suite = ET.SubElement(tests, "testsuite", name="Tiny Tapeout Prechecks")
            for name in tt.CHECKS:
                ET.SubElement(suite, "testcase", name=name, time="0")
            ET.ElementTree(tests).write(path)
            self.assertEqual(tt.signoff.precheck_result(path, tt.CHECKS, 0)["executed_checks"], 10)
            for change in ("skipped", "error", "duplicate", "missing"):
                modified = ET.fromstring(ET.tostring(tests))
                if change == "missing":
                    del modified[0][-1]
                elif change == "duplicate":
                    modified[0][0].set("name", tt.CHECKS[1])
                else:
                    ET.SubElement(modified[0][0], change)
                ET.ElementTree(modified).write(path)
                with self.assertRaises(ValueError):
                    tt.read_reports(path.parent)

    def test_metadata_and_original_pins_still_agree(self):
        for name, value in tt.METADATA.items():
            tt.file_record(tt.ROOT, name, value)
        workflow = tt.release.RELEASE_WORKFLOW.read_text()
        for name, value in tt.VIEWS.items():
            self.assertIn(f"{value}  release/{name}", workflow)
        self.assertIn(tt.release.NOVEMBER.action, workflow)
        self.assertNotEqual(tt.CURRENT.action, tt.release.NOVEMBER.action)

    def test_native_limits_match_all_ten_checks_and_run_budget(self):
        limits = tt.release.entry_policy(4800, len(tt.CHECKS))
        self.assertEqual(limits["memory_bytes"], 6 * 1024 ** 3)
        self.assertEqual(limits["cpus"], 1)
        self.assertEqual(limits["supervisor_seconds"], 4800)
        self.assertEqual(limits["complete_native_calls"], len(tt.DECKS))
        with self.assertRaises(ValueError):
            tt.release.entry_policy(4800, 9)
        with tempfile.TemporaryDirectory() as d, patch.object(tt.release.native, "native_function") as worker:
            path = Path(d) / "config.json"
            tt.signoff.write(path, dict(schema="pinwheel.entry-precheck-native.v1", resource_policy=limits))
            with self.assertRaises(ValueError):
                tt.release.entry_klayout(path, [], 300)
            worker.assert_not_called()
            tt.release.entry_klayout(path, ["-b"], 4800)
            worker.assert_called_once_with("native_klayout")
            worker.return_value.assert_called_once_with(path, ["-b"])


if __name__ == "__main__":
    unittest.main()
