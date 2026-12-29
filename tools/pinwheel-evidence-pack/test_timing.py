"""Small offline custody tests. Only the timing oracle and selection are synthetic."""
from concurrent.futures import ThreadPoolExecutor
import gzip
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import pack
import timing


def sample(load, sha):
    name = timing.selection.SELECTION
    return {name: sha, **load(name, sha)["inputs"]}, ("run",)


class CompressedTiming(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.origin = self.root / "source"
        self.archive = self.root / "archive"
        self.workspace = self.root / "workspace"
        self.build = self.origin / "build"
        self.inputs = self.build / "run/inputs"
        self.inputs.mkdir(parents=True)
        self.raw = b"*DATE a\n" + b"timing data" * 1000
        self.sha = pack.digest(self.raw)
        paths = {"run/inputs/A.spef": self.raw, "run/inputs/B.spef": self.raw,
                 "run/bad.log": b"negative hold\n", "run/route.drc": b""}
        for name, value in paths.items():
            (self.build / name).write_bytes(value)
        self.selector = self.origin / "selection.json"
        data = pack.encode(dict(inputs={name: pack.digest(value) for name, value in paths.items()}))
        self.selector.write_bytes(data)
        self.expected = pack.digest(data)
        self.object = self.archive / timing.PAYLOAD / (self.sha + ".gz")
        self.enterContext(patch.object(timing.selection, "dependencies", sample))
        self.oracle = self.enterContext(patch.object(timing.selection, "replay", return_value={"hold_fs": -1}))

    def collect(self):
        return timing.collect(self.build, self.selector, self.expected, self.archive)["seal_sha256"]

    def reseal(self, change):
        path = self.archive / "seal.json"
        seal = json.loads(path.read_bytes())
        change(seal)
        path.write_bytes(pack.encode(seal))
        return timing.digest(path)

    def test_restore_and_readback_without_original_or_connected_pack(self):
        planned = timing.collect(self.build, self.selector, self.expected)
        self.assertFalse(self.archive.exists())
        self.assertEqual(planned["logical_bytes"] - planned["unique_bytes"], len(self.raw))
        pin = self.collect()
        self.origin.rename(self.root / "unavailable")
        self.assertEqual(timing.verify(self.archive, pin)["objects"], 4)
        self.assertEqual(timing.verify(self.archive, pin, self.workspace)["files"], 5)
        self.archive.rename(self.root / "detached")
        self.assertEqual(timing.replay(self.workspace, pin)["hold_fs"], -1)
        folder = self.workspace / "build/run/inputs"
        a, b = folder / "A.spef", folder / "B.spef"
        self.assertFalse(a.samefile(b))
        a.write_bytes(self.raw.replace(b"DATE a", b"DATE b"))
        self.assertEqual(b.read_bytes(), self.raw)
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            timing.replay(self.workspace, pin)
        self.assertEqual(self.oracle.call_count, 2)

    def test_missing_volume_or_object(self):
        with self.assertRaisesRegex(ValueError, "mounted volume"):
            timing.verify(self.archive, "a" * 64)
        pin = self.collect()
        self.object.rename(self.root / "missing")
        with self.assertRaisesRegex(ValueError, "Missing"):
            timing.verify(self.archive, pin, self.workspace)
        self.assertFalse(self.workspace.exists())

    def test_wrong_selection_pin_and_changed_alias_rejected(self):
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            timing.collect(self.build, self.selector, "f" * 64, self.archive)
        (self.inputs / "B.spef").write_bytes(b"x" * len(self.raw))
        with self.assertRaisesRegex(ValueError, "content hash mismatch"):
            self.collect()
        self.assertFalse((self.archive / "seal.json").exists())

    def test_interrupted_writer_leaves_no_seal_or_reusable_attempt(self):
        with patch.object(pack, "checked_stream", side_effect=InterruptedError):
            with self.assertRaises(InterruptedError):
                self.collect()
        self.assertFalse((self.archive / "seal.json").exists())
        with self.assertRaises(FileExistsError):
            self.collect()

    def test_racing_writers_and_existing_restore_target(self):
        def race(_):
            try:
                return self.collect()
            except FileExistsError:
                return None

        with ThreadPoolExecutor(max_workers=2) as pool:
            pins = list(filter(None, pool.map(race, range(2))))
        self.assertEqual(len(pins), 1)
        self.workspace.mkdir()
        with self.assertRaises(FileExistsError):
            timing.verify(self.archive, pins[0], self.workspace)
        self.assertEqual(list(self.workspace.iterdir()), [])

    def test_corruption_on_each_side_of_compression(self):
        pin = self.collect()
        with self.assertRaisesRegex(ValueError, "SHA-256"):
            timing.verify(self.archive, "0" * 64)
        self.object.write_bytes(gzip.compress(b"x" * len(self.raw)))
        with self.assertRaisesRegex(ValueError, "Compressed object"):
            timing.verify(self.archive, pin)
        for extra, error in ((0, "hash mismatch"), (1, "grew")):
            self.object.write_bytes(gzip.compress(b"x" * (len(self.raw) + extra)))
            pin = self.reseal(lambda s: s["objects"][self.sha].update(
                gzip_bytes=self.object.stat().st_size, gzip_sha256=timing.digest(self.object)))
            with self.assertRaisesRegex(ValueError, error):
                timing.verify(self.archive, pin, self.workspace)
            self.assertFalse(self.workspace.exists())

    def test_missing_alias_is_not_a_complete_archive(self):
        self.collect()
        pin = self.reseal(lambda s: s["paths"].pop("run/inputs/B.spef"))
        with self.assertRaisesRegex(ValueError, "dependencies"):
            timing.verify(self.archive, pin)

    def test_unsafe_paths_even_if_resealed(self):
        self.collect()
        original = (self.archive / "seal.json").read_bytes()
        for name in ("../escape", "/absolute", "dir//file", "dir\\file"):
            (self.archive / "seal.json").write_bytes(original)
            pin = self.reseal(lambda s: s["paths"].update({name: self.sha}))
            with self.assertRaisesRegex(ValueError, "relative path"):
                timing.verify(self.archive, pin, self.workspace)
        self.assertFalse(self.workspace.exists())

    def test_symlinked_input_object_and_destination(self):
        copy = self.root / "alias"
        original = self.inputs / "B.spef"
        original.rename(copy)
        original.symlink_to(copy)
        with self.assertRaisesRegex(ValueError, "Symbolic link"):
            self.collect()
        original.unlink()
        copy.rename(original)
        pin = self.collect()
        self.workspace.symlink_to(self.origin)
        with self.assertRaisesRegex(ValueError, "Unsafe"):
            timing.verify(self.archive, pin, self.workspace)
        self.object.rename(copy)
        self.object.symlink_to(copy)
        with self.assertRaisesRegex(ValueError, "Symbolic link"):
            timing.verify(self.archive, pin)

    def test_insufficient_space_and_failed_review_block_collection(self):
        with patch.object(timing.shutil, "disk_usage") as space:
            space.return_value.free = 0
            with self.assertRaisesRegex(ValueError, "Insufficient"):
                self.collect()
        self.oracle.side_effect = ValueError("changed matrix")
        with self.assertRaisesRegex(ValueError, "changed matrix"):
            self.collect()
        self.assertFalse(self.archive.exists())

    def test_interrupted_restore_has_no_completion_marker(self):
        pin = self.collect()
        with patch.object(timing, "copy_input", side_effect=InterruptedError):
            with self.assertRaises(InterruptedError):
                timing.verify(self.archive, pin, self.workspace)
        self.assertFalse((self.workspace / "seal.json").exists())
        with self.assertRaises(FileNotFoundError):
            timing.replay(self.workspace, pin)
        with self.assertRaises(FileExistsError):
            timing.verify(self.archive, pin, self.workspace)
