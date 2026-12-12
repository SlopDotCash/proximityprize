#!/usr/bin/env python3
"""A rename failing partway through publishing must roll the set back."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import regenerate


class RegenerateRenameRollbackTests(unittest.TestCase):
    def test_failed_rename_restores_previous_and_removes_temps(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            first = root / "references.json"
            first.write_text("old references\n", encoding="utf-8")
            blocked = root / "lean-citations.json"
            blocked.mkdir()  # renaming a file onto a directory fails
            outputs = [
                (first, lambda p: p.write_text("new references\n", encoding="utf-8")),
                (blocked, lambda p: p.write_text("new citations\n", encoding="utf-8")),
            ]
            with self.assertRaises(OSError):
                regenerate._publish_generated(outputs)
            self.assertEqual(first.read_text(encoding="utf-8"), "old references\n")
            leftovers = [
                p.name for p in root.iterdir()
                if p.name.endswith((".tmp", ".bak"))
            ]
            self.assertEqual(leftovers, [])

    def test_failed_rename_removes_newly_created_file(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            first = root / "references.json"  # does not exist yet
            blocked = root / "lean-citations.json"
            blocked.mkdir()
            outputs = [
                (first, lambda p: p.write_text("new references\n", encoding="utf-8")),
                (blocked, lambda p: p.write_text("new citations\n", encoding="utf-8")),
            ]
            with self.assertRaises(OSError):
                regenerate._publish_generated(outputs)
            self.assertFalse(first.exists())


if __name__ == "__main__":
    unittest.main()
