#!/usr/bin/env python3
"""Scaffold writes must not truncate an existing file in place.

``write_if_allowed`` used ``Path.write_text``, which truncates the
target before writing: an interrupted ``--force`` update (or a failed
second write of the paper/metadata pair) left a truncated page or
metadata file behind instead of the previous complete one. Writes now
go to a temporary file beside the target and rename over it, so every
file stays either fully old or fully new.
"""
import os
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldAtomicWriteTests(unittest.TestCase):
    def test_failed_rename_keeps_previous_content(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "K.md"
            target.write_text("previous complete page\n", encoding="utf-8")
            with mock.patch.object(os, "replace", side_effect=OSError("disk full")):
                with self.assertRaises(OSError):
                    scaffold_paper.write_if_allowed(target, "new page\n", force=True)
            self.assertEqual(target.read_text(encoding="utf-8"), "previous complete page\n")
            self.assertEqual([p.name for p in Path(tmp).iterdir()], ["K.md"])

    def test_force_write_replaces_content_and_keeps_mode(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "K.md"
            target.write_text("old\n", encoding="utf-8")
            target.chmod(0o640)
            scaffold_paper.write_if_allowed(target, "new\n", force=True)
            self.assertEqual(target.read_text(encoding="utf-8"), "new\n")
            self.assertEqual(target.stat().st_mode & 0o777, 0o640)
            self.assertEqual([p.name for p in Path(tmp).iterdir()], ["K.md"])

    def test_new_file_is_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "sources" / "K" / "metadata.yml"
            scaffold_paper.write_if_allowed(target, "key: K\n", force=False)
            self.assertEqual(target.read_text(encoding="utf-8"), "key: K\n")
            self.assertEqual([p.name for p in target.parent.iterdir()], ["metadata.yml"])

    def test_existing_file_without_force_still_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "K.md"
            target.write_text("old\n", encoding="utf-8")
            with self.assertRaises(FileExistsError):
                scaffold_paper.write_if_allowed(target, "new\n", force=False)
            self.assertEqual(target.read_text(encoding="utf-8"), "old\n")


if __name__ == "__main__":
    unittest.main()
