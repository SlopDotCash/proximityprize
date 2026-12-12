"""Scaffolding must not write through symlinks planted in the KB tree."""

import sys
import tempfile
import unittest
from pathlib import Path

KB = Path(__file__).resolve().parents[1] / "kb"
sys.path.insert(0, str(KB))
import scaffold_paper  # noqa: E402


class ScaffoldSymlinkTests(unittest.TestCase):
    def test_dangling_symlink_target_is_not_created(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / "outside.md"
            paper = root / "papers" / "KEY.md"
            paper.parent.mkdir()
            paper.symlink_to(target)
            with self.assertRaises(FileExistsError):
                scaffold_paper.write_if_allowed(paper, "content\n", force=False)
            self.assertFalse(target.exists())

    def test_symlinked_parent_directory_is_not_written_through(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            real = root / "real"
            real.mkdir()
            linked = root / "sources" / "KEY"
            linked.parent.mkdir()
            linked.symlink_to(real, target_is_directory=True)
            with self.assertRaises(FileExistsError):
                scaffold_paper.write_if_allowed(
                    linked / "metadata.yml", "content\n", force=True)
            self.assertFalse((real / "metadata.yml").exists())

    def test_regular_path_is_written(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "papers" / "KEY.md"
            scaffold_paper.write_if_allowed(path, "content\n", force=False)
            self.assertEqual(path.read_text(encoding="utf-8"), "content\n")


if __name__ == "__main__":
    unittest.main()
