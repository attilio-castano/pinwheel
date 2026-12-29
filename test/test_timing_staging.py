"""Staging must preserve the scientific plan and independent probe edits."""
from concurrent.futures import ThreadPoolExecutor
import ctypes
import errno
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
from streaming_8x4_tt_rehearsal import digest
from streaming_tt_signoff import write
import timing_interface as interface
import timing_load as load
import timing_measure as measure
import timing_staging as staging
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


class CopyInput(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.source = self.root / "MIN.spef"
        self.target = self.root / "alt-MIN.spef"
        self.source.write_bytes(b"*DATE A\n" + b"data" * 1000)
        self.sha = digest(self.source)

    def copy(self):
        staging.copy_input(self.source, self.target, self.sha)

    def test_staged_data_does_not_inherit_a_read_only_executable_mode(self):
        inputs = self.root / "inputs"
        inputs.mkdir()
        self.target = inputs / self.target.name
        self.source.chmod(0o500)
        self.copy()
        self.assertEqual(self.source.stat().st_mode & 0o777, 0o500)
        self.assertEqual(self.target.stat().st_mode & 0o711, 0o600)
        self.target.write_bytes(b"changed")
        self.assertEqual(digest(self.source), self.sha)

    def test_missing_input_or_wrong_exact_digest(self):
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            staging.copy_input(self.source, self.target, "invalid")
        self.assertFalse(self.target.exists())
        self.source.unlink()
        with self.assertRaises(FileNotFoundError):
            self.copy()
        self.assertFalse(self.target.exists())
        self.source.write_bytes(b"*DATE B\n" + b"data" * 1000)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            self.copy()

    def test_reject_symlinks_including_dangling_destination(self):
        self.target.symlink_to(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "existing input"):
            self.copy()
        self.assertTrue(self.target.is_symlink())
        self.assertFalse((self.root / "missing").exists())
        alias = self.root / "alias"
        alias.symlink_to(self.root, target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "Unsafe"):
            staging.copy_input(self.source, alias / "new.spef", self.sha)
        link = self.root / "link.spef"
        link.symlink_to(self.source)
        with self.assertRaisesRegex(ValueError, "regular"):
            staging.copy_input(link, self.root / "new.spef", self.sha)

    def test_racing_writers_have_exactly_one_winner(self):
        def attempt(_):
            try:
                self.copy()
                return True
            except ValueError as error:
                self.assertIn("existing input", str(error))
                return False

        with ThreadPoolExecutor(max_workers=4) as pool:
            self.assertEqual(sum(pool.map(attempt, range(8))), 1)
        self.assertEqual(digest(self.target), self.sha)
        self.assertFalse(self.source.samefile(self.target))

    def test_unsupported_clone_falls_back_but_io_error_stops(self):
        with patch.object(sys, "platform", "darwin"), patch.object(ctypes, "CDLL") as libc:
            libc.return_value.clonefile.return_value = -1
            with patch.object(ctypes, "get_errno", return_value=errno.EIO):
                with self.assertRaises(OSError):
                    self.copy()
                self.assertFalse(self.target.exists())
            with patch.object(ctypes, "get_errno", return_value=errno.EXDEV):
                self.copy()
        self.assertEqual(digest(self.target), self.sha)
        self.target.write_bytes(b"changed")
        self.assertEqual(digest(self.source), self.sha)

    def test_unsupported_ioctl_still_checks_copy_and_never_truncates(self):
        with patch.object(sys, "platform", "linux"), patch.object(staging.fcntl, "FICLONE", 42, create=True), \
                patch.object(staging.fcntl, "ioctl", side_effect=OSError(errno.EOPNOTSUPP, "unsupported")) as ioctl:
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                staging.copy_input(self.source, self.target, "0" * 64)
            ioctl.assert_called_once()
            self.target.write_bytes(b"keep")
            with self.assertRaisesRegex(ValueError, "existing input"):
                self.copy()
            self.assertEqual(self.target.read_bytes(), b"keep")

    def test_no_alias_even_if_backend_returns_a_hard_link(self):
        with patch.object(staging, "_materialize", side_effect=lambda src, dst: dst.hardlink_to(src)):
            with self.assertRaisesRegex(ValueError, "Shared input"):
                self.copy()

    def test_reject_source_change_even_when_snapshot_is_correct(self):
        def change(src, dst):
            dst.write_bytes(src.read_bytes())
            src.write_bytes(b"different")

        with patch.object(staging, "_materialize", side_effect=change):
            with self.assertRaisesRegex(ValueError, "changed during staging"):
                self.copy()

    def test_alternate_load_models_use_receipt_on_stage_and_replay(self):
        (self.root / "extraction").mkdir()
        inputs = self.root / "timing/inputs"
        inputs.mkdir(parents=True)
        models = {}
        for rc in load.tc.RC:
            source = inputs / (rc + ".spef")
            source.write_text(rc)
            models[rc] = dict(extracted_sha256=digest(source))
        receipt = self.root / "extraction/receipt.json"
        report = self.root / "report.json"
        write(receipt, dict(models=models))
        write(report, dict(extraction=digest(receipt)))
        report_sha = digest(report)
        out = self.root / "attempt"
        (out / "inputs").mkdir(parents=True)
        plan = dict(inputs={})
        load.alternate_inputs(self.root, report_sha, out, plan, True)
        self.assertEqual(plan["inputs"], {"/work/alt-" + rc + ".spef": row["extracted_sha256"]
                                          for rc, row in models.items()})
        load.alternate_inputs(self.root, report_sha, out, dict(inputs={}), False)
        (inputs / "MIN.spef").write_bytes(b"wrong")
        for create in (False, True):
            fresh = self.root / str(create)
            (fresh / "inputs").mkdir(parents=True)
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                load.alternate_inputs(self.root, report_sha, fresh, dict(inputs={}), create)
        write(receipt, dict(models={}))
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            load.alternate_inputs(self.root, report_sha, out, dict(inputs={}), False)


class PrimaryInputs(unittest.TestCase):
    def test_plan_keeps_authority_if_file_changes_after_verification(self):
        import submission_extract as rcx
        from submission_sta_native import check

        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp).resolve()

            def fixture(name):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(name)
                return digest(path)

            config = fixture(f"pdk/{rcx.PDK}/libs.tech/librelane/sg13cmos5l_stdcell/config.tcl")
            base = fixture("librelane-base.sdc")
            netlist = rcx.TOP + ".v"
            view = fixture("views/" + netlist)
            lib = fixture("lib.lib")
            models, cases = {}, []
            for model in rcx.RULE_SHA:
                archive = f"timing/run/{model}/flow/01-openroad-rcx/nom/{rcx.TOP}.nom.spef"
                models[model] = dict(extracted_sha256=fixture(f"results/{model}.spef"),
                                     reference_sha256=fixture(archive))
                for corner in measure.tc.PVT:
                    cases.append(dict(model=model, corner=corner, env={"_CURRENT_CORNER_LIBS": "/work/lib.lib"},
                                      input_sha256={"/work/lib.lib": lib, "/work/inputs/core.sdc":
                                                    digest(rcx.ROOT / "physical/streaming-tt.sdc")}))
            out = root / "new"
            bad = out / "inputs/MIN.spef"

            def change_after_copy(source, target, sha):
                staging.copy_input(source, target, sha)
                if target == bad:
                    target.write_bytes(b"wrong")

            with (patch.object(rcx.timing, "CONFIG", config), patch.object(rcx.timing, "BASE_SDC", base),
                  patch.object(rcx, "VIEWS", {netlist: view}), patch.object(rcx, "IO", {}),
                  patch.object(rcx, "copy_input", side_effect=change_after_copy)):
                sha = rcx.stage_timing(out, root, root, dict(cases=cases), models, root)
            expected = measure.read_json(out / "inputs/plan.json")["inputs"]["/work/MIN.spef"]
            self.assertEqual(expected, models["MIN"]["extracted_sha256"])
            with self.assertRaisesRegex(ValueError, "Input changed"):
                check(bad, expected)
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                measure.validate_inputs(out, sha)
