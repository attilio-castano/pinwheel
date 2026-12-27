"""Readback controls for timing coverage and the independent stock route."""
import hashlib
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_timing as timing
import submission_stock as stock
import submission_extract as extract
from submission_sta_native import check


class ExtractionTests(unittest.TestCase):
    sample = (b'*DESIGN "test"\n*DATE "Monday"\n*VERSION "old"\n*C_UNIT 1 PF\n'
              b'*NAME_MAP\n*3 clk\n*4 ena\n*D_NET *3 1.2\n*RES\n1 *3 *4 2.0\n*END\n*D_NET *4 1e-3\n*END\n')

    def test_ignore_only_date_and_tool_revision_in_full_comparison(self):
        original = extract.spef_data(self.sample, "test")
        new = self.sample.replace(b"Monday", b"Tuesday").replace(b"old", b"new")
        self.assertEqual(extract.spef_data(new, "test"), original)
        self.assertNotEqual(extract.spef_data(new.replace(b"2.0", b"2.1"), "test"), original)
        for data in (new + b'*DATE "extra"\n', new.replace(b"*VERSION", b"*version"),
                     new.replace(b"test", b"another")):
            with self.assertRaises(ValueError):
                extract.spef_data(data, "test")

    def test_reject_incomplete_or_ambiguous_capacitance_totals(self):
        self.assertEqual(extract.inventory(self.sample, 2), {b"clk": 1.2, b"ena": 0.001})
        for old, new in [(b"PF", b"FF"), (b"*4 ena", b"*4 clk"), (b"*4 ena", b"*3 ena"),
                         (b"D_NET *4", b"D_NET *3"), (b"D_NET *4", b"D_NET *9"),
                         (b"1e-3", b"-1"), (b"1e-3", b"1e900"), (b"*END", b"")]:
            with self.assertRaises(ValueError):
                extract.inventory(self.sample.replace(old, new), 2)
        with self.assertRaises(ValueError):
            extract.inventory(self.sample)

    def test_new_opensta_still_requests_all_clock_edges(self):
        probe = extract.current_probe()
        self.assertIn("report_check_types -min_pulse_width -max_count 20000", probe)
        self.assertNotIn("min_pulse_width_check_slack", probe)
        self.assertNotIn("report_pulse_width_checks", probe)
        for block in ("COVERAGE_PULSE", "COVERAGE_SETUP"):
            for side in ("BEGIN", "END"):
                self.assertEqual(probe.count(f"PINWHEEL_{block}_{side}"), 1)

    def test_reopen_both_sides_of_every_extraction_pair(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            (root / "inputs").mkdir()
            (root / "results").mkdir()
            tasks, rows = [], {}

            def measure(key, corner):
                tasks.append(dict(name=key))
                path = root / "results" / (key + ".log")
                path.write_text(key)
                return dict(corner=corner, log_sha256=extract.digest(path),
                            setup=dict(paths=6051, worst_ns=0.5, violations=0),
                            hold=dict(paths=6051, worst_ns=-0.05, violations=1))

            for scenario in ("stock", "frozen"):
                cases = []
                for i in range(9):
                    corner = f"c{i}"
                    key = scenario + "-" + corner
                    cases.append(dict(measure(key, corner), archive_spef=measure("archive-" + key, corner)))
                rows[scenario] = dict(cases=cases, setup_ns=0.5, max_setup_violations=0,
                                      hold_ns=-0.05, max_hold_violations=1)
            extract.write(root / "inputs/plan.json", dict(tasks=tasks))
            extract.verify_matrix(root, rows)
            for field, bad in (("hold_ns", 0.01), ("cases", cases[:-1]), ("cases", [cases[1]] + cases[1:])):
                with self.assertRaises(ValueError):
                    extract.verify_matrix(root, dict(rows, frozen={**rows["frozen"], field: bad}))
            (root / "results/archive-frozen-c7.log").write_text("changed")
            with self.assertRaises(ValueError):
                extract.verify_matrix(root, rows)

    def test_compare_endpoint_slack_changes_with_matching_names(self):
        before = "\n".join(f"PINWHEEL_COVERAGE_PATH\tmin\tc{i}\t0.001" for i in range(6051))
        after = before.replace("c4\t0.001", "c4\t-0.001")
        result = extract.compare_slacks(after, before, "min")
        self.assertEqual(result, dict(changed=1, changed_verdicts=1, worst_pin="c4", max_absolute_change_ns=0.002))
        with self.assertRaisesRegex(ValueError, "endpoints changed"):
            extract.compare_slacks(after.replace("c4\t", "c404040\t"), before, "min")


class TimingTests(unittest.TestCase):
    def test_raw_path_census_rejects_duplicate_or_inconsistent_slacks(self):
        lines = [f"PINWHEEL_COVERAGE_PATH\tmin\tcell{i}/D\t0.031" for i in range(6051)]
        lines[11] = "PINWHEEL_COVERAGE_PATH\tmin\tcell11/D\t-0.001"
        stats = timing.path_stats("\n".join(lines), "min", -0.001)
        self.assertEqual((stats["endpoint"], stats["violations"]), ("cell11/D", 1))
        for records, worst in [(lines, 0.001), (lines[1:], -0.001), (lines + [lines[0]], -0.001),
                               (lines[1:] + [lines[2]], -0.001), (lines[:-1] + [lines[-1].replace("0.031", "nan")], -0.001)]:
            with self.assertRaises(ValueError):
                timing.path_stats("\n".join(records), "min", worst)

    def test_changed_worker_input_refused(self):
        with tempfile.TemporaryDirectory() as d:
            path = Path(d) / "test.sdc"
            path.write_bytes(b"original")
            value = hashlib.sha256(b"original").hexdigest()
            check(path, value)
            path.write_bytes(b"mistake")
            with self.assertRaises(ValueError):
                check(path, value)

    def test_identify_register_feedback_without_waiving_it(self):
        lines = []
        for i in range(6051):
            slack = -0.01 if i < 3 else 0.02
            start = ("u1/Q", "u1/Q", "ui_in[0]")[i] if i < 3 else f"u{i}/Q"
            lines.extend((f"PINWHEEL_COVERAGE_PATH\tmin\tu{i}/D\t{slack}",
                          f"PINWHEEL_HOLD_START\tu{i}/D\t{start}"))
        text = "\n".join(lines)
        self.assertEqual(timing.hold_paths(text, "u0/D"), dict(start="u1/Q", feedback=1,
                         register_to_register=2, worst_feedback_ns=-0.01))
        self.assertEqual(timing.path_stats(text, "min", -0.01)["violations"], 3)
        with self.assertRaisesRegex(ValueError, "launch pins"):
            timing.hold_paths(text + "\n" + lines[-1], "u0/D")

    def test_hold_only_probe_cannot_change_setup(self):
        with tempfile.TemporaryDirectory() as tmp:
            out = Path(tmp)
            for scenario, budget in {"stock": "0.25", **timing.HOLD_PROBES}.items():
                log = out / f"{scenario}-test.log"
                log.write_text("".join(f"PINWHEEL_COVERAGE_PATH\tmin\tu{i}\t{0.24-float(budget)}\n"
                                       f"PINWHEEL_COVERAGE_PATH\tmax\tu{i}\t1.1\n" for i in range(6051)))
            stats = timing.compare_budgets(out, ["test"])
            self.assertEqual(stats["distinct_hold_failures"], 6051)
            self.assertAlmostEqual(stats["inferred_zero_slack_uncertainty_ns"], 0.24)
            log.write_text(log.read_text().replace("\t1.1\n", "\t1.2\n", 1))
            with self.assertRaisesRegex(ValueError, "changed setup"):
                timing.compare_budgets(out, ["test"])

    def test_incomplete_synthesis_cannot_start_a_corpus_replay(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            stock.write(root / "execution.json", dict(mode="synthesis-only", status="incomplete"))
            with patch.object(stock.harden, "exercise_candidate") as sim, self.assertRaises(ValueError):
                stock.exercise_synthesis(root, root, root)
            sim.assert_not_called()

    def test_stock_and_frozen_roles_are_distinct(self):
        self.assertNotEqual(stock.STOCK, stock.harden.NOVEMBER)
        self.assertEqual(stock.STOCK.pdk, stock.CURRENT.pdk)
        self.assertEqual(stock.input_hashes().keys(), set(stock.harden.BASELINE))
        self.assertTrue(all(not k.startswith("release/") for k in stock.input_hashes()))
        with patch.dict(stock.INPUTS, {"src/core.sv": "0" * 64}), self.assertRaises(ValueError):
            stock.input_hashes()

    def test_standard_flow_binds_project_tools_pdk_and_run(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            args = (directory, "example/fixture", "1" * 40, "7")
            info = stock.hosted_identity(*args[1:])
            pdk = dict(FLOW_NAME="LibreLane", FLOW_VERSION=stock.STOCK.version, PDK=stock.PDK,
                       PDK_SOURCE="IHP-Open-PDK", PDK_VERSION=stock.STOCK.pdk)
            stock.write(directory / "pdk.json", pdk)
            stock.write(directory / "commit_id.json", info)
            with self.assertRaisesRegex(ValueError, "provenance"):
                stock.identity(*args)  # A custom-GDS receipt is not a standard-flow build.
            info["app"] = "Tiny Tapeout (detached) " + stock.STOCK.support[:8]
            for suffix in ("", ".git"):
                record = dict(info, repo=info["repo"] + suffix)
                stock.write(directory / "commit_id.json", record)
                self.assertEqual(stock.identity(*args), (record, pdk))
            for field in ("commit", "repo", "workflow_url", "app"):
                stock.write(directory / "commit_id.json", {**info, field: "other"})
                with self.assertRaisesRegex(ValueError, "provenance"):
                    stock.identity(*args)
            stock.write(directory / "commit_id.json", info)
            for field in pdk:
                stock.write(directory / "pdk.json", {**pdk, field: "other"})
                with self.assertRaisesRegex(ValueError, "tool and PDK"):
                    stock.identity(*args)

    def test_standard_flow_will_not_modify_a_development_checkout(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(stock, "ROOT", Path(tmp)):
            (Path(tmp) / "docs").mkdir()
            (Path(tmp) / "docs/research").mkdir()
            with self.assertRaisesRegex(ValueError, "sparse"):
                stock.hosted_inputs()
            self.assertFalse((Path(tmp) / "src/config.json").exists())

    def test_no_hardening_from_changed_staging(self):
        with tempfile.TemporaryDirectory() as temp:
            out = Path(temp)
            stock.write(out / "stage.json", dict(schema="pinwheel.streaming-8x4-tt-clean-stage.v1",
                                                handoff_sha256=stock.harden.NOVEMBER.handoff))
            with patch.object(stock.harden, "capture") as docker, self.assertRaisesRegex(ValueError, "inputs changed"):
                stock.harden.run(out, out, out, 1, 1, "1g", flow=stock.STOCK)
            docker.assert_not_called()

    def test_synthesis_is_never_a_layout(self):
        with tempfile.TemporaryDirectory() as temp:
            root = Path(temp)
            stock.write(root / "execution.json", dict(mode="synthesis-only", status="pass", exit_code=0))
            with self.assertRaisesRegex(ValueError, "no successful terminal full flow"):
                stock.harden.review_candidate(root, flow=stock.STOCK)

    def test_period_tolerance_applies_only_to_setup_readback(self):
        lines = "\n".join(f"PINWHEEL_COVERAGE_PATH\tmax\tu{i}/D\t231.554544" for i in range(6051))
        with self.assertRaisesRegex(ValueError, "does not match"):
            timing.path_stats(lines, "max", 231.55455)
        self.assertEqual(timing.path_stats(lines, "max", 231.55455, True)["violations"], 0)
        with self.assertRaisesRegex(ValueError, "does not match"):
            timing.path_stats(lines.replace("max", "min"), "min", 231.55455, True)
        with self.assertRaisesRegex(ValueError, "range"):
            timing.path_stats(lines, "max", 9, True)


if __name__ == "__main__":
    unittest.main()
