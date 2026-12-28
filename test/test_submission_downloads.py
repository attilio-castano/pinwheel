"""Check the read-only release comparison with offline GitHub CLI responses."""
import contextlib
import io
import json
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "scripts"))
import submission_downloads as download
from submission_downloads import package, tt


class DownloadTests(unittest.TestCase):
    def setUp(self):
        self.commit = "c" * 40
        self.tag = "fixture-1"
        self.run = "98765"
        self.identity = package.hosted_identity(download.REPO, self.commit, self.run)
        self.paths = package.technical_links(self.identity, self.tag)
        success = dict(status="completed", conclusion="success")
        self.data = dict(success, databaseId=int(self.run), url=self.identity["workflow_url"],
                         headBranch=self.tag, headSha=self.commit, attempt=1, workflowName=download.WORKFLOW,
                         event="workflow_dispatch", jobs=[dict(success, name=n) for n in ("gds", "precheck", "verify")])

    def test_require_exact_release_not_an_unrelated_green_run(self):
        def info(data):
            with patch.object(download, "gh", return_value=json.dumps(data)):
                return download.run_info(self.run, self.commit)

        self.assertEqual(info(self.data), self.data)
        jobs = self.data["jobs"]
        for change in (dict(databaseId=12), dict(url=download.URL), dict(event="push"), dict(attempt=0),
                       dict(headSha="e" * 40), dict(workflowName="Ordinary CI"), dict(status="queued"),
                       dict(conclusion="cancelled"), dict(jobs=jobs[:-1]), dict(jobs=jobs + [jobs[0]]),
                       dict(jobs=jobs[:2] + [dict(jobs[-1], conclusion="skipped")])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                info(dict(self.data, **change))
        with patch.object(download, "gh") as gh:
            for run in ("", "0", "-1", "4/attempts/1", "1\n"):
                with self.assertRaises(ValueError):
                    download.run_info(run, self.commit)
            gh.assert_not_called()

    def test_public_repo_published_release_and_live_tag(self):
        repo = dict(url=download.URL, visibility="PUBLIC")
        release = dict(tagName=self.tag, isDraft=False, url=download.URL + "/releases/tag/" + self.tag)

        def public(r, data, sha):
            with patch.object(download, "gh", side_effect=[json.dumps(r), json.dumps(data)]), \
                    patch.object(package, "remote_tag", return_value=sha):
                download.check_public(self.tag, self.commit)

        public(repo, release, self.commit)
        for args in ((dict(repo, visibility="INTERNAL"), release, self.commit),
                     (dict(repo, visibility="PRIVATE"), release, self.commit),
                     (repo, dict(release, isDraft=True), self.commit), (repo, release, "d" * 40)):
            with self.assertRaises(ValueError):
                public(*args)

    def test_bind_downloaded_artifacts_and_demo_to_local(self):
        with tempfile.TemporaryDirectory() as tmp, \
                patch.object(package, "artifact_hashes", return_value={"file": "a"}) as check, \
                patch.object(package, "hosted_reports", return_value={"passed": True}):
            root = Path(tmp)
            folder = root / "pinwheel-verification"
            folder.mkdir()
            geometry = {"cells": 1}
            report = dict(design="frozen", artifact=dict(identity=self.identity, geometry=geometry, sha256={"file": "a"}),
                          release_tag=self.tag, precheck={"passed": True})
            demo = dict(trace={"edges": 2}, sensor={"sample": 1}, report_sha256="b")
            gates = dict(portable={"wire": 4}, demo=demo,
                         package=dict(readback=dict(geometry=geometry), asset_sha256="a"))
            local = dict(design="frozen", commit=self.commit, gates=gates)

            def compare(*, data=self.data, paths=self.paths, wire=4, received=report, seen=demo):
                (folder / "verified-submission.json").write_text(json.dumps(received))
                (folder / "pinwheel-links.md").write_text(paths)
                (folder / "portable-tests.log").write_text("output\n" + json.dumps(dict(wire=wire)) + "\n")
                return download.compare(root, data, local, lambda _: seen)

            self.assertEqual(compare()["identity"], self.identity)
            check.assert_called_once_with(root / "tt_submission", self.identity, "frozen")
            for change in (dict(data=dict(self.data, headBranch="main")), dict(wire=3),
                           dict(paths="something else"), dict(received=dict(report, design="guard-03")),
                           dict(seen=dict(demo, trace={})),
                           dict(seen=dict(demo, sensor={})), dict(received=dict(report, precheck={})),
                           dict(received=dict(report, artifact={})), dict(received=dict(report, release_tag="../x"))):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    compare(**change)

    def test_attempt_change_or_wrong_asset_preserves_files_without_a_pass(self):
        with tempfile.TemporaryDirectory() as tmp, patch.object(tt, "ROOT", Path(tmp).resolve()), \
                patch.object(download, "check_public"), contextlib.redirect_stdout(io.StringIO()):
            asset = Path(tmp) / package.ASSET
            asset.write_bytes(b"fixture")
            receipt = dict(tag=self.tag, asset_sha256=download.digest(asset))
            local = dict(commit=self.commit, tag="test")

            def fetch(*args):
                if args[:2] == ("release", "download"):
                    self.assertEqual(args[2], self.tag)
                    self.assertIn(package.ASSET, args)
                    (Path(args[-1]) / package.ASSET).write_bytes(asset.read_bytes())
                else:
                    self.assertEqual(args[:3], ("run", "download", self.run))
                    self.assertIn(args[args.index("--name") + 1], download.ARTIFACTS)

            def collect(result=receipt, attempt=1):
                with patch.object(download, "gh", side_effect=fetch), \
                        patch.object(download, "run_info", side_effect=[self.data, dict(self.data, attempt=attempt)]), \
                        patch.object(download, "compare", return_value=result):
                    return download.collect(self.run, local, None, lambda: self.commit)

            with self.assertRaisesRegex(ValueError, "SHA-256"):
                collect(dict(receipt, asset_sha256="0" * 64))
            with self.assertRaisesRegex(ValueError, "attempt"):
                collect(attempt=2)
            out = collect()
            self.assertEqual(len(list(out.parent.glob("*/run.json"))), 3)
            self.assertEqual(list(out.parent.glob("*/comparison.json")), [out / "comparison.json"])
