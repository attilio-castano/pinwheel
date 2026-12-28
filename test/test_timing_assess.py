"""Independent controls for combining timing, route and electrical evidence."""
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import timing_assess as assess


class Assessment(unittest.TestCase):
    def test_replay_reopens_named_receipts_and_refuses_overrides(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(assess.tc, "BASE", Path(tmp).resolve()):
            root, evidence = assess.tc.BASE, {}
            for name in ("review", "transitions", *assess.OPTIONAL):
                (root / name).mkdir()
                path = root / name / "report.json"
                path.write_text("{}")
                evidence[name] = dict(tag=name, sha256=assess.digest(path))
            record = dict(schema="pinwheel.timing-assessment.v1", attempt="chip", evidence=evidence)
            (root / "saved").mkdir()
            (root / "saved/report.json").write_text(json.dumps(record))
            def replay(**overrides):
                options = dict(attempt=None, tag=None, replay="saved") | dict.fromkeys(evidence)
                return assess.restore(assess.argparse.Namespace(**(options | overrides)))
            self.assertEqual(replay(), record)
            for bad in (dict(tag="copy"), dict(graph="other"), dict(review="new"), dict(attempt="different")):
                with self.assertRaises(ValueError):
                    replay(**bad)
            (root / "interface/report.json").write_text("changed")
            with self.assertRaises(ValueError):
                replay()

    def test_early_and_alternate_extraction_can_limit_reserve(self):
        base = dict(hold_fs=15150, setup_fs=434360, hold_pin="a", setup_pin="b")
        groups = dict(timing=base, logic=dict(passed=True))
        self.assertTrue(assess.measured_margin(groups, 15000)["measured_guard_met"])
        groups.update(interface=dict(base, hold_fs=14999, hold_pin="c"),
                      resistance=dict(base, setup_fs=13200, setup_pin="d"))
        result = assess.measured_margin(groups, 15000)
        self.assertFalse(result["measured_guard_met"])
        self.assertEqual(result["measured_minima"]["hold"], dict(group="interface", fs=14999, pin="c"))
        self.assertEqual(result["measured_minima"]["setup"], dict(group="resistance", fs=13200, pin="d"))
        self.assertTrue(assess.measured_margin(groups, 13200)["measured_guard_met"])

    def test_all_corners_and_all_gates(self):
        matrix = {"one": {"a": ("s", 4000, 12), "b": ("t", 1000, 11)},
                  "two": {"a": ("t", 1, 200), "b": ("s", 5, 13)}}
        checks = {k: {"pulse_ns": 5, "limits": {name: {"violations": 0} for name in assess.tm.shifts.LIMITS}}
                  for k in matrix}
        report = assess.stats(matrix, checks)
        self.assertTrue(report["passed"])
        self.assertEqual((report["hold_pin"], report["setup_pin"]), ("a", "b"))
        self.assertEqual((report["hold_fs"], report["setup_fs"]), (1, 11))
        checks["one"]["limits"]["max_slew"]["violations"] = 1
        self.assertFalse(assess.stats(matrix, checks)["passed"])
        checks["one"]["limits"]["max_slew"]["violations"] = 0
        checks["two"]["pulse_ns"] = -0.00001
        self.assertFalse(assess.stats(matrix, checks)["passed"])
        checks["two"]["pulse_ns"] = 5
        matrix["two"]["a"] = ("t", -1, -1)
        matrix["one"]["a"] = ("s", -20, 5)
        report = assess.stats(matrix, checks)
        self.assertFalse(report["passed"])
        self.assertEqual((report["negative_hold"], report["negative_setup"]), (1, 1))
        with self.assertRaises(ValueError):
            assess.stats(matrix, {"one": checks["one"]})
        del checks["two"]["limits"]["max_fanout"]
        with self.assertRaises(ValueError):
            assess.stats(matrix, checks)

    def test_route_binding(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(assess.tc, "BASE", Path(tmp).resolve()):
            root = assess.tc.BASE
            parent, work = root / "place", root / "wires"
            for p in (parent, work):
                (p / "route").mkdir(parents=True)
                (p / "route/edits.json").write_text("{}")
                (p / "route/implemented.v").write_text("parent netlist")
            (parent / "route/design.odb").write_bytes(b"parent design")
            matrix = {"corner": {"a/D": ("a/Q", -200, 600000)}}
            screen = dict(schema="pinwheel.timing-screen.v1", counts={"buf_1": 1}, qualified_timing=False,
                          guard_fs=5000, matrix_sha256=assess.tc.FROZEN_MATRIX, assumptions_fs=assess.tc.OPTIONS)
            for name, key, text in [("windows", "output", "a/D\t5200\t595000\tbuf_1\n"),
                                    ("matrix", "input", "matrix"), ("options", "options", "options")]:
                path = parent / (name + ".tsv")
                path.write_text(text)
                screen[key + "_sha256"] = assess.digest(path)
            (parent / "screen.json").write_text(json.dumps(screen))
            plan = dict(scope="all", guard_fs=5000, choices={"a/D": "buf_1"}, matrix_sha256=assess.tc.FROZEN_MATRIX,
                        screen_sha256=assess.digest(parent / "screen.json"))
            (parent / "request.json").write_text(json.dumps(plan))
            retry = dict(plan, parent="place", reroute=["n"], inspect=False,
                         parent_request_sha256=assess.digest(parent / "request.json"),
                         parent_odb_sha256=assess.digest(parent / "route/design.odb"),
                         parent_edits_sha256=assess.digest(parent / "route/edits.json"))
            (work / "request.json").write_text(json.dumps(retry))
            self.assertEqual(assess.lineage(work, matrix), (["place", "wires"], 5000))
            for change in ({"guard_fs": 0}, {"choices": {}}, {"inspect": True}, {"parent": ".."}):
                (work / "request.json").write_text(json.dumps(dict(retry, **change)))
                with self.assertRaises(ValueError):
                    assess.lineage(work, matrix)
            (work / "request.json").write_text(json.dumps(retry))
            (work / "route/implemented.v").write_text("other netlist")
            with self.assertRaises(ValueError):
                assess.lineage(work, matrix)
