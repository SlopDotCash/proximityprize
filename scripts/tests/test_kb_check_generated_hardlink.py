#!/usr/bin/env python3
"""An untracked catalog must not be refreshed through a hard link.

refresh_untracked_catalog refuses to write through a symlink, but a
hard-linked catalog path is the same inode as some other file:
write_text truncated that file with the generated catalog.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import check_generated


class RefreshUntrackedCatalogHardlinkTests(unittest.TestCase):
    def refresh(self, root, path):
        untracked = SimpleNamespace(returncode=1, stderr=b"")
        with mock.patch.object(check_generated, "REPO_ROOT", root), \
                mock.patch.object(check_generated.subprocess, "run",
                                  return_value=untracked):
            check_generated.refresh_untracked_catalog(path, "generated\n")

    def test_hardlinked_catalog_does_not_overwrite_its_other_name(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            outside = Path(tmp) / "outside.json"
            outside.write_text("keep me\n", encoding="utf-8")
            path = root / "docs" / "kb" / "_generated" / "declarations.json"
            path.parent.mkdir(parents=True)
            path.hardlink_to(outside)
            with self.assertRaises(RuntimeError):
                self.refresh(root, path)
            self.assertEqual(outside.read_text(encoding="utf-8"), "keep me\n")

    def test_regular_untracked_catalog_is_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            path = root / "docs" / "kb" / "_generated" / "declarations.json"
            self.refresh(root, path)
            self.assertEqual(path.read_text(encoding="utf-8"), "generated\n")


if __name__ == "__main__":
    unittest.main()
