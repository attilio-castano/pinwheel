"""Tiny local controls. No live run tree or preexisting archive is touched."""
import shutil
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import inventory_runs as index


class RunIndex(unittest.TestCase):
    def setUp(self):
        work = tempfile.TemporaryDirectory()
        self.addCleanup(work.cleanup)
        base = Path(work.name)
        self.source, self.out, self.copy = (base / x for x in ("runs", "catalog", "view"))
        (self.source / "a").mkdir(parents=True)
        (self.source / "b").mkdir()
        (self.source / "a" / "raw").write_bytes(b"bad")
        self.path = self.out / "index.json"

    def test_relocation_and_subset(self):
        pin, rows = index.record(self.source, self.out)
        self.assertEqual((rows["a"]["bytes"], rows["b"]["files"]), (3, 0))
        shutil.copytree(self.source, self.copy, copy_function=shutil.copy)
        self.assertEqual(index.check(self.copy, self.path, pin), rows)
        with self.assertRaisesRegex(ValueError, "pin"):
            index.check(self.copy, self.path, "0"*64)
        (self.copy / "a" / "raw").write_bytes(b"BAD")
        with self.assertRaisesRegex(ValueError, "mismatch"):
            index.check(self.copy, self.path, pin)
        self.assertEqual(index.check(self.copy, self.path, pin, ["b"]), {"b": rows["b"]})
        with self.assertRaisesRegex(ValueError, "invalid"):
            index.check(self.copy, self.path, pin, ["../runs/b"])

    def test_incomplete_or_later_runs(self):
        pin, rows = index.record(self.source, self.out)
        self.copy.mkdir()
        shutil.copytree(self.source / "a", self.copy / "a")
        with self.assertRaisesRegex(ValueError, "mismatch"):
            index.check(self.copy, self.path, pin)
        (self.source / "c").mkdir()
        with self.assertRaisesRegex(ValueError, "mismatch"):
            index.check(self.source, self.path, pin)
        for root in (self.copy, self.source):
            self.assertEqual(index.check(root, self.path, pin, ["a"]), {"a": rows["a"]})
        raw = self.copy / "a" / "raw"
        raw.chmod(raw.stat().st_mode ^ 0o100)
        with self.assertRaisesRegex(ValueError, "mismatch"):
            index.check(self.copy, self.path, pin, ["a"])

    def test_refuse_overlay_and_links(self):
        with self.assertRaisesRegex(ValueError, "outside"):
            index.record(self.source, self.source / "audit")
        self.assertFalse((self.source / "audit").exists())
        (self.source / "link").symlink_to("a")
        with self.assertRaisesRegex(ValueError, "links"):
            index.record(self.source, self.out)
        self.assertFalse(self.path.exists())
        with self.assertRaises(FileExistsError):
            index.record(self.source, self.out)

    def test_detect_edit_between_hashes(self):
        original = index.files.inventory

        def changing(root, **kw):
            result = original(root, **kw)
            (root / "a" / "raw").write_bytes(b"different")
            return result

        with patch.object(index.files, "inventory", changing), self.assertRaisesRegex(ValueError, "stability"):
            index.record(self.source, self.out)
        self.assertFalse(self.path.exists())


if __name__ == "__main__":
    unittest.main()
