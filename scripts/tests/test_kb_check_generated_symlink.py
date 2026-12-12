"""An untracked KB catalog must not be refreshed through a symlink."""

import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

import check_generated


class RefreshUntrackedCatalogSymlinkTests(unittest.TestCase):
    def refresh(self, root: Path, path: Path) -> None:
        untracked = SimpleNamespace(returncode=1, stderr=b"")
        with mock.patch.object(check_generated, "REPO_ROOT", root), \
                mock.patch.object(check_generated.subprocess, "run",
                                  return_value=untracked):
            check_generated.refresh_untracked_catalog(path, "generated\n")

    def catalog(self, root: Path) -> Path:
        return root / "docs" / "kb" / "_generated" / "declarations.json"

    def test_symlinked_catalog_does_not_overwrite_its_target(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            outside = Path(tmp) / "outside.json"
            outside.write_text("keep me\n", encoding="utf-8")
            path = self.catalog(root)
            path.parent.mkdir(parents=True)
            path.symlink_to(outside)
            with self.assertRaises(RuntimeError):
                self.refresh(root, path)
            self.assertEqual(outside.read_text(encoding="utf-8"), "keep me\n")

    def test_dangling_symlinked_catalog_creates_nothing_at_its_target(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            outside = Path(tmp) / "outside.json"
            path = self.catalog(root)
            path.parent.mkdir(parents=True)
            path.symlink_to(outside)
            with self.assertRaises(RuntimeError):
                self.refresh(root, path)
            self.assertFalse(outside.exists())

    def test_symlinked_catalog_directory_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            outside_dir = Path(tmp) / "outside"
            outside_dir.mkdir()
            path = self.catalog(root)
            path.parent.parent.mkdir(parents=True)
            path.parent.symlink_to(outside_dir, target_is_directory=True)
            with self.assertRaises(RuntimeError):
                self.refresh(root, path)
            self.assertFalse((outside_dir / "declarations.json").exists())

    def test_regular_untracked_catalog_is_still_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp) / "repo"
            path = self.catalog(root)
            self.refresh(root, path)
            self.assertEqual(path.read_text(encoding="utf-8"), "generated\n")


if __name__ == "__main__":
    unittest.main()
