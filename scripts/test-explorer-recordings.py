#!/usr/bin/env python3
"""Exercise Explorer publication, recording admission and corruption checks."""

from __future__ import annotations

import copy
import hashlib
import importlib.util
import json
import re
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
from xml.etree import ElementTree


spec = importlib.util.spec_from_file_location("explorer_builder", Path(__file__).with_name("build-explorer.py"))
builder = importlib.util.module_from_spec(spec)
spec.loader.exec_module(builder)


def page_payload(page, element="explorer-data"):
    marker = f'<script id="{element}" type="application/json">'
    _, encoded = page.split(marker, 1)
    return builder.read_json(encoded.split("</script>", 1)[0])


class ExplorerRecordings(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.explorer = builder.EXPLORER
        cls.cache = builder.CACHE
        cls.output = builder.OUTPUT
        cls.recordings = builder.read_recordings()

    def setUp(self):
        self.directory = tempfile.TemporaryDirectory(prefix="pinwheel-explorer-recordings-")
        base = Path(self.directory.name)
        builder.EXPLORER = base / "explorer"
        builder.CACHE = base / "cache"
        builder.OUTPUT = base / "site" / "index.html"
        builder.EXPLORER.mkdir()
        builder.CACHE.mkdir()
        for name in ("content.json", "uart.svg", "routing.webp", "samplers.webp", "recordings.json",
                     *builder.RECORDING_FILES):
            shutil.copyfile(self.explorer / name, builder.EXPLORER / name)
        for pattern in ("*.template.html", "*.css", "*.js"):
            for path in self.explorer.glob(pattern):
                shutil.copyfile(path, builder.EXPLORER / path.name)

    def tearDown(self):
        builder.EXPLORER, builder.CACHE, builder.OUTPUT = self.explorer, self.cache, self.output
        self.directory.cleanup()

    def write_cache(self, name, recording):
        (builder.CACHE / name).write_text(json.dumps(recording))

    def changed_recording(self, name):
        recording = copy.deepcopy(self.recordings[name])
        if name == "clock-traces.json":
            recording["reads"]["late"]["sample"] -= 1
            return recording
        trace = recording["traces"][0] if "traces" in recording else recording
        trace["title"] += " changed"
        return recording

    def test_clean_build_reads_only_retained_recordings(self):
        self.assertFalse(builder.OUTPUT.exists())
        (builder.CACHE / "buffered-session.json").write_text("{")
        with patch.object(sys, "argv", ["build-explorer.py", "--check"]):
            builder.main()
        self.assertFalse(builder.OUTPUT.exists())
        with patch.object(sys, "argv", ["build-explorer.py"]):
            builder.main()
        page = builder.OUTPUT.read_text()
        self.assertEqual(page.count("data:image/webp;base64,"), 2)
        self.assertNotIn("explorer-data", page)
        content = page_payload(page, "page-data")
        experiment_path = builder.OUTPUT.parent / builder.explorer_site.EXPERIMENTS["EQUIVALENCE"]
        experiment = experiment_path.read_text()
        clocks = self.recordings["clock-traces.json"]
        observation = (builder.OUTPUT.parent / builder.explorer_site.EXPERIMENTS["OBSERVATION"]).read_text()
        observation_data = page_payload(observation, "page-data")
        self.assertEqual(observation_data["stop"], clocks["stop"])
        self.assertNotIn("transfers", content)
        self.assertEqual(content["sda"], clocks["stop"]["revised"]["sda"][-12:])
        write = clocks["stop"]["revised"]
        release = write["stop"]
        self.assertEqual(content["sda"][8:], write["sda"][release:])
        self.assertEqual(write["sda"][release:release + 3], "111")
        self.assertEqual(write["seen"][release:release + 3], "001")
        self.assertEqual(page_payload(experiment, "page-data")["reads"], clocks["reads"])
        self.assertIn("registered.length = clocks + 1", experiment)
        architecture = (builder.OUTPUT.parent / builder.explorer_site.EXPERIMENTS["ARCHITECTURE"]).read_text()
        self.assertEqual(page_payload(architecture, "page-data")["programs"],
                         [{"actions": 31, "required": 32}, {"actions": 32, "required": 33}])
        self.assertIn("26.46%", architecture)
        self.assertIn("348,206", architecture)
        self.assertIn("473,520", architecture)
        self.assertIn("experiments/extra-clock/index.html", page)
        self.assertIn("../../index.html#paired-successors", experiment)
        outputs = {str(path.relative_to(builder.OUTPUT.parent)): path.read_text()
                   for path in builder.OUTPUT.parent.rglob("*.html")}
        self.assertEqual(set(outputs), set(builder.explorer_site.ROUTES.values()))
        self.assertEqual(len(outputs), 7)
        self.assertIn("Edge 22,323", page)
        for key, dest in builder.explorer_site.EXPERIMENTS.items():
            self.assertIn(dest, page)
            self.assertIn(dest.removeprefix("experiments/"), outputs["experiments/index.html"])
            self.assertIn(f'evidence/index.html#{key.lower()}', outputs[dest])
        for html in outputs.values():
            self.assertNotRegex(html, r"__[A-Z_]+__")
            self.assertNotRegex(html, r'<(script|img) [^>]*src="(?!data:)')
        self.assertEqual(content["cases"], builder.deadline_cases())
        session = self.recordings["buffered-session.json"]
        self.assertEqual(len(observation_data["transfers"]), 3)
        for plot, run in zip(observation_data["transfers"], session["transfers"], strict=True):
            frames = session["frames"][run["startFrame"]:run["completeFrame"]]
            self.assertEqual(plot["out"], [frame["state"]["levels"] & 1 for frame in frames])
            self.assertEqual(plot["clock"], [(frame["state"]["levels"] >> 1) & 1 for frame in frames])
            self.assertEqual(plot["reply"], [frame["rawInputs"] & 1 for frame in frames])
        with patch.object(sys, "argv", ["build-explorer.py", "--reference"]):
            builder.main()
        self.assertEqual(builder.OUTPUT.read_text(), page)
        self.assertEqual(experiment_path.read_text(), experiment)
        payload = page_payload((builder.OUTPUT.parents[1] / "explorer-reference" / "index.html").read_text())
        self.assertEqual(payload["trace"], self.recordings["uart-trace.json"])
        self.assertEqual(payload["bufferedSession"], self.recordings["buffered-session.json"])
        self.assertEqual(payload["protocolTraces"],
            self.recordings["spi-traces.json"]["traces"] + self.recordings["i2c-traces.json"]["traces"])
        self.assertFalse((builder.EXPLORER / "index.html").exists())

    def test_readme_uart_figure_matches_recording(self):
        recording = self.recordings["uart-trace.json"]
        active = recording["frames"][:recording["activeCycles"]]
        samples = [int(frame["tx"]) for frame in active]
        self.assertEqual((recording["byte"], len(samples), recording["cyclesPerBit"]), (0x53, 40, 4))
        svg = ElementTree.parse(self.explorer / "uart.svg")
        labels = [int(el.text) for el in svg.findall(".//{*}text") if el.text in ("0", "1")]
        self.assertEqual(samples, [bit for bit in labels for _ in range(4)])
        # The first clock starts at x=40. Read the plotted level at each interval.
        path = svg.find("./{*}path[@fill='none']").get("d")
        turns = [(int(x), int(y)) for x, y in re.findall(r"H(\d+)V(\d+)", path)]
        self.assertEqual(turns[0], (40, 100))
        for cycle, bit in enumerate(samples):
            _, level = max(turn for turn in turns if turn[0] <= 40 + cycle * 21)
            self.assertEqual(level, 52 if bit else 100)

    def test_clock_controls_match_the_digital_recordings(self):
        clocks = self.recordings["clock-traces.json"]
        for wire, sample, phase in (("baseline", 5, 8), ("late", 6, 8), ("low", 5, 9)):
            read = clocks["reads"][wire]
            self.assertEqual(read["sample"] - read["rise"], sample)
            self.assertEqual(read["nextRise"] - read["sample"], phase)
            self.assertEqual(read["scl"][read["sample"] - 1: read["sample"] + 1], "10")
            self.assertEqual(read["payload"], 0x96)
        for variant, field, value in (("low", "held", 0), ("late", "payload", 0)):
            candidate = copy.deepcopy(clocks)
            candidate["reads"][variant][field] = value
            with self.assertRaises(ValueError):
                builder.explorer_clocks.validate(candidate)
        candidate = copy.deepcopy(clocks)
        candidate["stop"]["revised"]["seen"] = candidate["stop"]["revised"]["sda"]
        with self.assertRaisesRegex(ValueError, "STOP traces|two-clock echo"):
            builder.explorer_clocks.validate(candidate)
        candidate = copy.deepcopy(clocks)
        read = candidate["reads"]["baseline"]
        read["sda"] = read["sda"].translate(str.maketrans("01", "10"))
        with self.assertRaisesRegex(ValueError, "address on the wires"):
            builder.explorer_clocks.validate(candidate)

    def test_source_links_resolve_in_the_referenced_revision(self):
        check = builder.explorer_site.check_reference

        def historical(revision, path):
            self.assertEqual((revision, path), ("a" * 40, "old.md"))
            return b"## Earlier study\n"

        check("a" * 40, "old.md", "earlier-study", historical)
        for fragment in ("missing-section", "L1-L2", "L1-L0"):
            with self.assertRaisesRegex(ValueError, "Missing repository target"):
                check("a" * 40, "old.md", fragment, historical)

    def test_broken_navigation_fails_before_any_page_is_written(self):
        path = builder.EXPLORER / "extra-clock.template.html"
        path.write_text(path.read_text().replace("__HOME__#paired-successors", "__HOME__#missing-section"))
        with patch.object(sys, "argv", ["build-explorer.py"]):
            with self.assertRaisesRegex(ValueError, "Broken link"):
                builder.main()
        self.assertFalse(builder.OUTPUT.parent.exists())

    def test_streaming_deadline_lesson(self):
        page, _ = builder.bundle()
        payload = page_payload(page)
        lesson = payload["deadline"]
        self.assertEqual(lesson["cases"], [
            {"firstHigh": 27, "visible": 29, "capturedBits": 585},
            {"firstHigh": 28, "visible": 30, "capturedBits": 585},
            {"firstHigh": 29, "visible": 31, "capturedBits": 11},
        ])
        excerpts = [payload["sources"][f"checkout:{r['path']}:{r['start']}:{r['end']}"]["text"]
                    for r in lesson["sources"]]
        for claim in ("theorem last_poll ", "theorem one_poll_late ", "def i2c_checks", "27 and 28", "29 faults"):
            self.assertIn(claim, "\n".join(excerpts))
        self.assertIn('id="one-clock"', page)
        self.assertIn("paired-successors", [item["id"] for item in payload["decisions"]])

    def test_digest_ignores_json_layout_and_member_order(self):
        for recording in self.recordings.values():
            reordered = {key: recording[key] for key in reversed(recording)}
            self.assertEqual(builder.canonical_sha256(recording),
                builder.canonical_sha256(json.loads(json.dumps(reordered, indent=4))))

    def test_refresh_rejects_malformed_candidate(self):
        (builder.CACHE / "buffered-session.json").write_text("{")
        with patch.object(sys, "argv", ["build-explorer.py", "--refresh-receipts"]):
            with self.assertRaises(json.JSONDecodeError):
                builder.main()
        self.assertFalse(builder.OUTPUT.exists())

    def test_refresh_promotes_valid_candidate_to_retained_json(self):
        name = "i2c-traces.json"
        candidate = self.changed_recording(name)
        self.write_cache(name, candidate)
        with patch.object(sys, "argv", ["build-explorer.py", "--refresh-receipts"]):
            builder.main()
        (builder.CACHE / name).unlink()
        self.assertEqual(builder.read_recordings()[name], candidate)
        self.assertEqual(builder.read_receipts()["recordings"][name]["sha256"],
            builder.canonical_sha256(candidate))
        with patch.object(sys, "argv", ["build-explorer.py", "--check"]):
            builder.main()

    def test_changed_recordings_fail_before_writing_html(self):
        for name in builder.RECORDING_FILES:
            with self.subTest(recording=name):
                path = builder.EXPLORER / name
                original = path.read_bytes()
                path.write_text(json.dumps(self.changed_recording(name)))
                with patch.object(sys, "argv", ["build-explorer.py"]):
                    with self.assertRaisesRegex(ValueError, "Recording data or receipt changed"):
                        builder.main()
                self.assertFalse(builder.OUTPUT.exists())
                path.write_bytes(original)

    def test_missing_recording_cannot_fall_back_to_generated_assets(self):
        name = "buffered-session.json"
        self.write_cache(name, self.recordings[name])
        with patch.object(sys, "argv", ["build-explorer.py"]):
            builder.main()
            (builder.EXPLORER / name).unlink()
            with self.assertRaises(FileNotFoundError):
                builder.main()

    def test_source_tree_binding_cannot_fall_back_to_checkout(self):
        path = builder.EXPLORER / "recordings.json"
        original = json.loads(path.read_text())
        generation = self.recordings["buffered-session.json"]["sourceRevision"]
        for tree, error in (
            ("HEAD", "full Git commit ID"),
            ("0" * 40, "Missing source at recording tree"),
            ("6c3233654f3054bc370e024677d76dbd3d37324e", "Missing source at recording tree"),
        ):
            with self.subTest(tree=tree):
                receipt = copy.deepcopy(original)
                receipt["sourceTrees"][generation] = tree
                path.write_text(json.dumps(receipt))
                with self.assertRaisesRegex(ValueError, error):
                    builder.bundle()

    def test_recorded_source_excerpts_ignore_checkout_edits(self):
        page, _ = builder.bundle()
        before = page_payload(page)
        trace = before["bufferedSession"]
        tree = before["snapshot"]["recordingSourceTrees"][trace["id"]]
        reference = trace["stages"][0]["sources"][0]
        path = reference["path"]
        key = f"{tree}:{path}:{reference['start']}:{reference['end']}"
        excerpt = before["sources"][key]
        self.assertEqual(excerpt["revision"], tree)
        self.assertEqual(excerpt["sha256"], hashlib.sha256(builder.git_source(tree, path)).hexdigest())
        self.assertEqual(excerpt["text"], "\n".join(
            builder.git_source(tree, path).decode().splitlines()[reference["start"] - 1:reference["end"]]))

        read_bytes = Path.read_bytes

        def changed_checkout(file):
            data = read_bytes(file)
            if file in {builder.ROOT / path, builder.ROOT / "lakefile.toml"}:
                return b"-- Changed working-tree source\n" + data
            return data

        with patch.object(Path, "read_bytes", changed_checkout):
            page, _ = builder.bundle()
        after = page_payload(page)
        self.assertEqual(after["sources"][key], excerpt)
        self.assertEqual(after["bufferedSession"], trace)

    def test_receipt_hash_and_summary_changes_fail(self):
        original = json.loads((builder.EXPLORER / "recordings.json").read_text())
        for field, changed in (("sha256", "0" * 64), ("frameCount", 0)):
            with self.subTest(field=field):
                receipt = copy.deepcopy(original)
                receipt["recordings"]["buffered-session.json"][field] = changed
                (builder.EXPLORER / "recordings.json").write_text(json.dumps(receipt))
                with self.assertRaisesRegex(ValueError, "Recording data or receipt changed"):
                    builder.bundle()

    def test_missing_receipt_fails_normal_build(self):
        (builder.EXPLORER / "recordings.json").unlink()
        with self.assertRaisesRegex(ValueError, "Missing recordings.json"):
            builder.bundle()

    def test_refresh_rejects_stale_sources_before_any_write(self):
        name = "buffered-session.json"
        recording = copy.deepcopy(self.recordings[name])
        recording["sourceHashes"][next(iter(recording["sourceHashes"]))] = "0" * 64
        self.write_cache(name, recording)
        receipt = builder.EXPLORER / "recordings.json"
        retained = builder.EXPLORER / name
        before = receipt.read_bytes(), retained.read_bytes()
        with patch.object(sys, "argv", ["build-explorer.py", "--refresh-receipts"]):
            with self.assertRaisesRegex(ValueError, "Recorded trace source changed"):
                builder.main()
        self.assertEqual((receipt.read_bytes(), retained.read_bytes()), before)
        self.assertFalse(builder.OUTPUT.exists())


if __name__ == "__main__":
    unittest.main()
