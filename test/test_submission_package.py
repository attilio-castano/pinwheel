"""Check the release transport without a PDK, an account or a real layout."""
import importlib.util
from pathlib import Path
import re
import sys
import tempfile
import unittest
from unittest import mock
import warnings
from zipfile import ZipFile

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_package as pkg
import submission_precheck as tt


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.archive = self.root / "input.zip"
        self.target = self.root / "workspace"
        self.id = pkg.hosted_identity("project/pinwheel", "a" * 40, "104")

    def test_input_manifest_and_reproducible_archive(self):
        with mock.patch.object(pkg, "INPUTS", tt.METADATA):
            other = self.root / "copy.zip"
            for path in (self.archive, other):
                pkg.write_zip(path, tt.ROOT, pkg.INPUTS)
                pkg.verify_zip(path, pkg.INPUTS)
            self.assertEqual(self.archive.read_bytes(), other.read_bytes())
            with self.assertRaisesRegex(ValueError, "Changed ZIP member"):
                pkg.verify_zip(other, {**pkg.INPUTS, "LICENSE": "a" * 64})
            with self.assertRaisesRegex(ValueError, "Unexpected package"):
                pkg.verify_zip(other, {"LICENSE": pkg.INPUTS["LICENSE"]})
            pkg.prepare(self.archive, self.target)
            with self.assertRaises(FileExistsError):
                pkg.prepare(self.archive, self.target)

    def test_reject_archive_change_and_noncanonical_contents(self):
        for i, names in enumerate([["LICENSE"], ["LICENSE", "LICENSE"], ["LICENSE", "../outside"], []]):
            archive = self.root / str(i)
            with warnings.catch_warnings(), ZipFile(archive, "x") as z:
                warnings.simplefilter("ignore", UserWarning)
                for name in names:
                    z.writestr(name, b"substituted")
            with mock.patch.object(pkg, "INPUTS", {"LICENSE": tt.METADATA["LICENSE"]}):
                with self.assertRaises(ValueError):
                    pkg.prepare(archive, self.root / f"trial{i}")
        self.assertFalse((self.root / "outside").exists())

    def test_recovery_checks_the_whole_asset_before_writing(self):
        inputs = {"release/NOTICE": pkg.INPUTS["NOTICE"], "LICENSE": pkg.INPUTS["LICENSE"]}
        with mock.patch.object(tt, "VIEWS", {"NOTICE": inputs["release/NOTICE"]}), \
                mock.patch.object(pkg, "INPUTS", inputs):
            for name, valid in (("good", True), ("bad", False)):
                archive = self.root / (name + ".zip")
                with ZipFile(archive, "x") as z:
                    z.write(tt.ROOT / "NOTICE", "release/NOTICE")
                    z.write(tt.ROOT / ("LICENSE" if valid else "NOTICE"), "LICENSE")
                if valid:
                    pkg.restore_views(self.target, asset=archive)
                    self.assertEqual((self.target / "NOTICE").read_bytes(), (tt.ROOT / "NOTICE").read_bytes())
                    with self.assertRaises(FileExistsError):
                        pkg.restore_views(self.target, asset=archive)
                else:
                    with self.assertRaisesRegex(ValueError, "input changed"):
                        pkg.restore_views(self.root / "bad", asset=archive)
                    self.assertFalse((self.root / "bad").exists())
                    with self.assertRaisesRegex(ValueError, "Unexpected rehearsal archive"):
                        pkg.restore_views(self.root / "bad", bundle=archive)

    def test_two_implementations_and_no_mixed_release(self):
        self.assertEqual(pkg.manifest(tt.FROZEN), pkg.INPUTS)
        self.assertEqual(set(pkg.manifest(tt.GUARD)), set(pkg.INPUTS))
        self.assertEqual({p for p, sha in pkg.INPUTS.items() if pkg.manifest(tt.GUARD)[p] != sha},
                         {"release/" + name for name in tt.VIEWS})
        self.assertEqual(tt.view_hashes(tt.FROZEN)[tt.TOP + ".gds"], tt.release.GDS)
        self.assertEqual(tt.view_hashes(tt.GUARD)[tt.TOP + ".gds"],
                         "2a490f4a76476430fac18d8b6589bf18379849eb423703e6b593fad4226bda27")
        with self.assertRaises(ValueError):
            pkg.manifest("guard-04")
        with self.assertRaisesRegex(ValueError, "frozen fallback"):
            pkg.restore_views(self.target, bundle=self.archive, design=tt.GUARD)

        # Exercise all eight triples without depending on private CAD files.
        import hashlib
        names = list(tt.VIEWS)
        def pins(design):
            return {name: hashlib.sha256((name + design).encode()).hexdigest() for name in names}

        with mock.patch.object(tt, "GUARD_VIEWS", pins(tt.GUARD)), \
                mock.patch.object(pkg, "INPUTS", {"release/" + n: v for n, v in pins(tt.FROZEN).items()}):
            for mask in range(8):
                archive = self.root / f"{mask}.zip"
                with ZipFile(archive, "x") as z:
                    for i, name in enumerate(names):
                        z.writestr("release/" + name, name + (tt.GUARD if mask & (1 << i) else tt.FROZEN))
                for design in tt.DESIGNS:
                    directory = self.root / f"{mask}-{design}"
                    if mask == (7 if design == tt.GUARD else 0):
                        pkg.prepare(archive, directory, design)
                        if design == tt.GUARD:
                            entries = pkg.restore_views(self.target, asset=archive, design=design)
                            self.assertEqual({r["path"]: r["sha256"] for r in entries}, pins(design))
                    else:
                        with self.assertRaisesRegex(ValueError, "Changed ZIP member"):
                            pkg.prepare(archive, directory, design)
                        self.assertFalse(directory.exists())

    def test_release_environment_passes_the_design_to_recovery(self):
        script = tt.ROOT / "scripts/prepare-submission.py"
        spec = importlib.util.spec_from_file_location("prepare_release", script)
        entry = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(entry)
        lease = self.root / "heavy.lock"
        lease.touch()
        base = [str(script), "--out", str(self.target), "--tools", str(self.root), "--lease", str(lease)]
        with mock.patch.object(entry, "prepare") as prepare:
            for flags, design in (([], tt.FROZEN), (["--design", tt.GUARD], tt.GUARD)):
                with mock.patch.object(sys, "argv", [*base, *flags, "--asset", str(self.archive)]):
                    entry.main()
                self.assertEqual(prepare.call_args.args[-2:], (self.archive, design))
            with mock.patch.object(sys, "argv", [*base, "--design", tt.GUARD, "--bundle", str(self.archive)]), \
                    mock.patch.object(sys, "stderr"), self.assertRaises(SystemExit):
                entry.main()
            self.assertEqual(prepare.call_count, 2)
        self.assertFalse(self.target.exists())

    def test_hosted_provenance_is_bound_to_run_and_revision(self):
        self.assertEqual(self.id, dict(app="custom_gds action", commit="a" * 40,
                                      repo="https://github.com/project/pinwheel",
                                      workflow_url="https://github.com/project/pinwheel/actions/runs/104"))
        for repo, commit, run in [("project", "a" * 40, "104"), ("o/r", "main", "104"),
                                  ("o/r", "a" * 40, "0")]:
            with self.assertRaises(ValueError):
                pkg.hosted_identity(repo, commit, run)

    def test_preview_cannot_satisfy_hosted_verifier(self):
        for name in pkg.ARTIFACT:
            path = self.root / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(b"example")
        with mock.patch.object(pkg, "staged_files"), mock.patch.object(pkg, "layouts_equal") as compare:
            for identity in (pkg.PREVIEW, dict(self.id, commit="b" * 40),
                             dict(self.id, workflow_url="https://github.com/project/pinwheel/actions/runs/11")):
                pkg.signoff.write(self.root / pkg.COMMIT, identity)
                with self.assertRaisesRegex(ValueError, "provenance"):
                    pkg.artifact(self.root, self.id)
            compare.assert_not_called()
            pkg.signoff.write(self.root / pkg.COMMIT, self.id)
            self.assertEqual(pkg.artifact(self.root, self.id)["identity"], self.id)
            compare.assert_called_once()
            (self.root / "extra").touch()
            with self.assertRaisesRegex(ValueError, "contents"):
                pkg.artifact(self.root, self.id)

    def test_staged_views_bound_to_reviewed_bytes(self):
        views = self.root / "views"
        views.mkdir()
        path = views / "example.gds"
        path.write_bytes(b"correct")
        with mock.patch.object(tt, "VIEWS", {path.name: tt.digest(path)}):
            tt.stage(self.target, views)
            path.write_bytes(b"changed")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                tt.stage(self.root / "bad", views)
            (self.target / "tt_submission" / path.name).write_bytes(b"modified")
            with self.assertRaisesRegex(ValueError, "SHA-256"):
                tt.staged_files(self.target)

    def test_latest_action_checks_annotated_or_lightweight_tag_without_fetch(self):
        direct = f"{tt.CURRENT.action}\t{pkg.ACTION_TAG}\n"
        annotated = f"{'a'*40}\t{pkg.ACTION_TAG}\n"
        target = f"{tt.CURRENT.action}\t{pkg.ACTION_TAG}^{{}}\n"
        with mock.patch.object(pkg.subprocess, "check_output") as remote:
            for text in (direct, annotated + target, target + annotated):
                remote.return_value = text
                self.assertEqual(pkg.check_action_tag()["commit"], tt.CURRENT.action)
                self.assertEqual(remote.call_args.args[0][:2], ["git", "ls-remote"])
            for text in ("", annotated, target, direct + direct,
                         direct + target.replace(tt.CURRENT.action, "b" * 40),
                         direct.replace("tags", "heads")):
                remote.return_value = text
                with self.assertRaises(ValueError):
                    pkg.check_action_tag()

    def test_form_links_point_to_reviewed_files_and_run(self):
        for design, count in ((tt.FROZEN, 9), (tt.GUARD, 13)):
            with self.subTest(design=design):
                links = pkg.technical_links(self.id, "ttihp27a-v1", design)
                self.assertIn(self.id["workflow_url"], links)
                self.assertIn("/releases/download/ttihp27a-v1/" + pkg.ASSET, links)
                self.assertIn(tt.view_hashes(design)[tt.TOP + ".gds"], links)
                self.assertEqual("#physical-build" in links, design == tt.GUARD)
                self.assertEqual("#change-a-running-program" in links, design == tt.GUARD)
                sources = re.findall(r"/(?:tree|blob)/([a-f0-9]{40})/([^)]+)", links)
                self.assertEqual(len(sources), count)
                for commit, target in sources:
                    self.assertEqual(commit, self.id["commit"])
                    path, _, anchor = target.partition("#")
                    source = tt.ROOT / path
                    self.assertTrue(source.exists(), target)
                    if anchor:
                        self.assertIn("## " + anchor.replace("-", " "), source.read_text().lower())
        for identity, tag in ((pkg.PREVIEW, "v1"), (self.id, "v1/other"), (self.id, "v1\n")):
            with self.assertRaises(ValueError):
                pkg.technical_links(identity, tag)

    def test_manual_workflow_tracks_pins_and_paths(self):
        self.assertEqual({item["path"] for item in pkg.source_inputs()},
                         {*tt.METADATA, "NOTICE", *("src/" + k for k in pkg.RTL)})
        workflow = (tt.ROOT / ".github/workflows/ttihp27a.yml").read_text()
        self.assertIn("on:\n  workflow_dispatch:\n", workflow)
        self.assertNotIn("  push:", workflow)
        self.assertIn("default: frozen", workflow)
        self.assertIn("          - guard-03", workflow)
        self.assertEqual(workflow.count('--design "$PINWHEEL_DESIGN"'), 3)
        for job in ("custom_gds", "precheck"):
            self.assertIn(f"TinyTapeout/tt-gds-action/{job}@{tt.CURRENT.action}", workflow)
        self.assertEqual(workflow.count("tools-ref: " + tt.CURRENT.support), 2)
        for path in ("ttihp27a", "ttihp27a-stock"):
            steps = (tt.ROOT / f".github/workflows/{path}.yml").read_text()
            self.assertLess(steps.index("scripts/submission_package.py check-action"),
                            steps.index("uses: TinyTapeout/tt-gds-action"))
        for name in tt.VIEWS:
            self.assertIn("release/" + name, workflow)
        self.assertIn(pkg.ASSET, workflow)
        self.assertIn("scripts/check-submission.py --portable", workflow)
        self.assertIn("            portable-tests.log\n", workflow)
        self.assertIn("verify-hosted candidate reports", workflow)
        self.assertIn("ref: " + tt.CURRENT.pdk, workflow)
        self.assertIn("--netlist candidate/tt_submission/" + tt.TOP + ".v", workflow)
        self.assertIn("cmp docs/images/hx711-gain.svg build/entry-demo/hosted/gain.svg", workflow)
        self.assertIn("build/entry-demo/hosted/report.json", workflow)
        for model in ("rtl", "gates"):
            self.assertIn(f"            build/entry-demo/hosted/{model}.bin\n", workflow)
        self.assertIn('--tag "$GITHUB_REF_NAME"', workflow)
        self.assertIn('cat pinwheel-links.md >> "$GITHUB_STEP_SUMMARY"', workflow)
        self.assertIn("            pinwheel-links.md\n", workflow)
        self.assertIn("oss-cad-suite-linux-x64-20260913.tgz", workflow)
        self.assertIn("3df702b34cb83ed7bc540c02fa26008b7cfa379b645f441f0de876a84873da6b", workflow)
        self.assertIn("sha256sum -c -", workflow)


if __name__ == "__main__":
    unittest.main()
