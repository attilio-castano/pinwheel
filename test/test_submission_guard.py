"""The guarded release keeps the old design and rail evidence separate."""
from copy import deepcopy
import hashlib
import json
from pathlib import Path
from unittest.mock import patch
import sys
import tempfile
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_guard_activity as activity
import submission_guard_feeds as feeds
import submission_guard_contacts as contacts
import submission_guard_power as power
import submission_guard_geometry as geometry
import submission_guard_review as review
from submission_precheck import FROZEN, GUARD, GUARD_VIEWS, VIEWS
import submission_selector as selector
from streaming_8x4_hold_cap_ir_readback import instance_voltages


class GuardTests(unittest.TestCase):
    def test_separate_timing_restore_cannot_replace_local_or_change_pinned_data(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp).resolve()
            live, restored = root / "live", root / "restored"
            live.mkdir()
            restored.mkdir()
            inputs = {}
            for i in range(40):
                folder = (live if i else restored) / f"case-{i}"
                folder.mkdir()
                data = str(i).encode()
                (folder / "report.json").write_bytes(data)
                inputs[folder.name] = hashlib.sha256(data).hexdigest()
            record = dict(inputs=inputs, gds=review.GDS, qualified_timing=False, tapeout_ready=False)
            with patch.object(review, "BASE", live), patch.object(power, "BASE", live), \
                    patch.object(review.replay, "guard_record", return_value=record):
                with self.assertRaisesRegex(ValueError, "Missing timing"):
                    review.timing_reports()
                _, found = review.timing_reports(restored)
                self.assertEqual(found["case-0"], restored / "case-0")
                self.assertEqual(found["case-1"], live / "case-1")
                alias = root / "alias"
                alias.symlink_to(restored, target_is_directory=True)
                with self.assertRaisesRegex(ValueError, "real restored"):
                    review.timing_reports(alias)
                report = restored / "case-0/report.json"
                report.write_bytes(b"other")
                with self.assertRaisesRegex(ValueError, "SHA-256"):
                    review.timing_reports(restored)
                report.write_bytes(b"0")
                (live / "case-0").mkdir()
                with self.assertRaisesRegex(ValueError, "exactly the missing"):
                    review.timing_reports(restored)
                with self.assertRaisesRegex(ValueError, "Missing regular"):
                    review.timing_reports()
                (live / "case-0/report.json").write_bytes(b"0")
                self.assertEqual(review.timing_reports()[1]["case-0"], live / "case-0")

    def test_replay_rejects_changed_observation_or_silence(self):
        line = "STREAM_QUAD 1 2 3 4 5 6 7 8\n"
        expected = [tuple(range(1, 9))]
        activity.observed("VCD info\n" + line, expected)
        for text in ("", line * 2, line.replace("4", "5")):
            with self.assertRaises(ValueError):
                activity.observed(text, expected)
        self.assertIn("$dumpvars(0,dut)", activity.instrument())
        self.assertNotIn("/dev/stdin", activity.instrument())
        self.assertIn("read_vcd -scope streaming_quad_host_bridge/dut", power.analysis())
        self.assertNotIn("set_power_activity", power.analysis())
        self.assertNotIn("@", power.analysis())

    def test_census_requires_all_distinct_cell_voltages(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            path = root / "VPWR-voltage.csv"
            header = "Instance,Terminal,Layer,X location,Y location,Voltage\n"
            a = "a,VDD,Metal1,0,1,1.199\n"
            b = "b,VDD,Metal1,0,2,1.198\n"
            pins = {("a", "VDD"), ("b", "VDD")}
            path.write_text(header + a + b)
            self.assertEqual(instance_voltages(root, "VPWR", pins, instances=2), {"a": 1.199, "b": 1.198})
            with self.assertRaises(ValueError):
                instance_voltages(root, "VPWR", pins)
            for bad in (a, a + a, a + b.replace("VDD", "VSS"), a + b.replace("1.198", "nan")):
                path.write_text(header + bad)
                with self.assertRaises(ValueError):
                    instance_voltages(root, "VPWR", pins, instances=2)

    def test_mirrored_projection_uses_bottom_metal_and_all_nodes(self):
        data = dict(fixed=dict(leaf_nm=[707520, 3462480, 1724160, 710640], orientation="FS"),
                    leaf_metal4_landings_nm={"via": [-730, -12910, 730, 12910]},
                    projected={"VPWR": 1}, contacts={"VPWR": [[723920, 4098720, "via"]]})
        rectangles = [(15.35, 0, 17.45, 710.64)]
        nodes = {(16400, 69600), (16400, 74400), (16400, 12000)}
        boxes = contacts.landings(data, "VPWR")
        self.assertEqual(boxes[0], dict(rail="VPWR", layer="Metal4", x_um=16.4, y_um=74.4,
                                        width_um=1.46, height_um=25.82))
        self.assertEqual(contacts.resolve(boxes, "VPWR", rectangles, nodes)[1],
                         [(16400, 69600), (16400, 74400)])
        for bad in (boxes * 2, [dict(boxes[0], x_um=30)], [dict(boxes[0], y_um=200)]):
            with self.assertRaises(ValueError):
                contacts.resolve(bad, "VPWR", rectangles, nodes)
        data["fixed"]["orientation"] = "N"
        with self.assertRaises(ValueError):
            contacts.landings(data, "VPWR")

    def test_guard_dc_pairing(self):
        rows = [dict(case=name, contacts=supply, power_w=w, edges=719961, outside_table=92291,
                     rails={rail: dict(segments=dict(Metal1=dict(outside_table=count)))
                            for rail, count in (("VGND", 58564), ("VPWR", 33727))})
                for name, w in (("demo", 0.023), ("reset-upload", 0.024)) for supply in (None, "slot")]
        self.assertEqual(geometry.matrix(rows), "slot")
        with self.assertRaises(ValueError):
            geometry.matrix(rows[1:])
        for k, v in (("case", "demo"), ("contacts", "other"), ("contacts", None), ("power_w", 0.023),
                     ("edges", 719960), ("outside_table", 92290), ("rails", {})):
            bad = deepcopy(rows)
            bad[-1][k] = v
            with self.assertRaises(ValueError):
                geometry.matrix(bad)

    def test_selector_matches_all_parent_views(self):
        check = Path("check")
        for design, pins, other in ((FROZEN, VIEWS, GUARD), (GUARD, GUARD_VIEWS, FROZEN)):
            parent = dict(schema="pinwheel.local-parent.v2", design=design, pins=pins)
            with patch.object(selector, "read_json", return_value=parent), patch.object(selector, "file_record") as f:
                self.assertEqual(selector.parent_views(check, design), parent)
                self.assertEqual(f.call_count, len(pins))
                with self.assertRaises(ValueError):
                    selector.parent_views(check, other)
                parent["pins"] = {**pins, "extra": "tampered"}
                with self.assertRaises(ValueError):
                    selector.parent_views(check, design)
        with patch.object(selector, "read_json", return_value=dict(schema="pinwheel.local-parent.v1")), \
                patch.object(selector, "file_record"):
            selector.parent_views(check, FROZEN)
            with self.assertRaises(ValueError):
                selector.parent_views(check, GUARD)

    def test_projected_landing_excludes_internal_edges_without_assuming_flow_direction(self):
        mapping = {"a": 0, "b": 0, "c": 1}
        edges = [("a", "b", "4.000e-03"), ("a", None, "2.000e-06"), ("b", "c", "1.000e-06"),
                 (None, "c", "0.000e+00")]
        totals = feeds.crossings(edges, mapping, 2)
        self.assertEqual(list(map(float, totals)), [0.003001, 0.0010005])
        self.assertEqual(feeds.crossings([(b, a, v) for a, b, v in edges], mapping, 2), totals)
        for drop in (edges[:2], edges[1:2], edges[:1] + edges[-1:]):
            with self.assertRaises(ValueError):
                feeds.crossings(drop, mapping, 2)
        for raw in ("nan", "-1.000e-06", "1e-06", "1.0000e-06", "0.001e-03"):
            with self.assertRaises(ValueError):
                feeds.upper_ma(raw)

    def test_engineering_readback_rejects_changed_limits_or_wrong_demo(self):
        demo = dict(trace=dict(edges=22323), sensor=dict(paused=True))
        limits = b"limits"
        row = dict(design=GUARD, pins=GUARD_VIEWS, qualified=False, submitted=False, hosted=False,
                   limits_sha256=hashlib.sha256(limits).hexdigest(),
                   selector=dict(trace=demo["trace"], sensor=review.identity(demo["sensor"])))
        manifest = dict(schema="pinwheel.guard-engineering-inputs.v1", tags={k: k for k in review.ROLE},
                        sources={**{k: "a" * 64 for k in review.ROLE + ("a", "b", "c", "d")},
                                 "replay-pins-" + GUARD: review.replay.PINS}, checks=review.identity(row))
        with tempfile.TemporaryDirectory() as tmp, patch.object(review, "REVIEWED", review.identity(row)):
            out = Path(tmp)
            (out / review.SUMMARY).write_text(json.dumps(row))
            (out / review.SOURCES).write_text(json.dumps(manifest))
            (out / review.LIMITS).write_bytes(limits)
            self.assertEqual(review.readback(out, GUARD, demo)["pins"], GUARD_VIEWS)
            with self.assertRaises(ValueError):
                review.readback(out, FROZEN, demo)
            for bad in (dict(demo, sensor={}), dict(demo, trace={})):
                with self.assertRaises(ValueError):
                    review.readback(out, GUARD, bad)
            for field, changed in (("pins", VIEWS), ("qualified", True), ("extra", 1)):
                (out / review.SUMMARY).write_text(json.dumps({**row, field: changed}))
                with self.assertRaises(ValueError):
                    review.readback(out, GUARD, demo)
            (out / review.SUMMARY).write_text(json.dumps(row))
            (out / review.LIMITS).write_bytes(limits + b"0")
            with self.assertRaises(ValueError):
                review.readback(out, GUARD, demo)

    def test_diagnostic_input_tags_stay_local(self):
        for bad in ("", "../victim", "/tmp", None, "nested/tag"):
            with self.assertRaises(ValueError):
                power.local(bad)
