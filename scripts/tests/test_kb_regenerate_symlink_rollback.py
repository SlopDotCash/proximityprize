#!/usr/bin/env python3
"""Regenerate rollback must restore a symlinked target as a symlink.

The backup copied the link target's contents, so a rename failing
partway rolled a symlinked generated file back as a regular file --
the link itself was lost. A dangling symlink was worse: copy2 raised
FileNotFoundError before anything was published.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import regenerate


class RegenerateSymlinkRollbackTests(unittest.TestCase):
    def test_failed_rename_restores_the_symlink_itself(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            elsewhere = root / "elsewhere.json"
            elsewhere.write_text("old\n", encoding="utf-8")
            first = root / "references.json"
            first.symlink_to(elsewhere)
            blocked = root / "lean-citations.json"
            blocked.mkdir()
            outputs = [
                (first, lambda p: p.write_text("new\n", encoding="utf-8")),
                (blocked, lambda p: p.write_text("new\n", encoding="utf-8")),
            ]
            with self.assertRaises(OSError):
                regenerate._publish_generated(outputs)
            self.assertTrue(first.is_symlink())
            self.assertEqual(first.resolve(), elsewhere.resolve())
            self.assertEqual(elsewhere.read_text(encoding="utf-8"), "old\n")
            leftovers = [p.name for p in root.iterdir()
                         if p.name.endswith((".tmp", ".bak"))]
            self.assertEqual(leftovers, [])

    def test_dangling_symlink_target_is_replaced(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            first = root / "references.json"
            first.symlink_to(root / "missing.json")
            regenerate._publish_generated(
                [(first, lambda p: p.write_text("new\n", encoding="utf-8"))])
            self.assertFalse(first.is_symlink())
            self.assertEqual(first.read_text(encoding="utf-8"), "new\n")
            self.assertFalse((root / "missing.json").exists())


if __name__ == "__main__":
    unittest.main()
