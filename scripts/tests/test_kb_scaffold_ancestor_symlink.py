"""A symlinked ancestor above papers//sources/ must not redirect scaffolding.

The symlink checks used to stop at the file, its parent and its
grandparent. For the metadata target that is ``metadata.yml``,
``sources/<key>`` and ``sources`` -- so a symlinked ``docs/kb/`` (or
``docs/``, for both targets) was followed and the stub was written
outside the KB tree while the run reported success.
"""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

KB = Path(__file__).resolve().parents[1] / "kb"
sys.path.insert(0, str(KB))
import scaffold_paper  # noqa: E402


class ScaffoldAncestorSymlinkTests(unittest.TestCase):
    def make_tree(self, root: Path, linked: str) -> Path:
        """Repo-shaped tree under ``root`` with one ancestor symlinked out.

        ``linked`` is the repo-relative ancestor (``docs`` or ``docs/kb``)
        replaced by a symlink to a real directory outside the tree, with
        the usual papers/sources directories inside it.
        """
        outside = root / "outside"
        (outside / "kb" / "papers").mkdir(parents=True)
        (outside / "kb" / "sources").mkdir(parents=True)
        (outside / "papers").mkdir(parents=True)
        (outside / "sources").mkdir(parents=True)
        link = root / "repo" / linked
        link.parent.mkdir(parents=True)
        try:
            link.symlink_to(
                outside if linked == "docs" else outside / "kb",
                target_is_directory=True,
            )
        except OSError:
            self.skipTest("Creating a symlink requires platform support")
        return outside

    def test_symlinked_kb_directory_is_not_written_through(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            outside = self.make_tree(root, "docs/kb")
            repo = root / "repo"
            metadata = repo / "docs/kb/sources/KEY/metadata.yml"
            with mock.patch.object(scaffold_paper, "REPO_ROOT", repo):
                with self.assertRaises(FileExistsError):
                    scaffold_paper.write_if_allowed(
                        metadata, "content\n", force=False)
            self.assertFalse((outside / "kb/sources/KEY/metadata.yml").exists())

    def test_symlinked_docs_directory_is_not_written_through(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            outside = self.make_tree(root, "docs")
            repo = root / "repo"
            paper = repo / "docs/kb/papers/KEY.md"
            with mock.patch.object(scaffold_paper, "REPO_ROOT", repo):
                with self.assertRaises(FileExistsError):
                    scaffold_paper.write_if_allowed(
                        paper, "content\n", force=True)
            self.assertFalse((outside / "kb/papers/KEY.md").exists())

    def test_regular_nested_path_under_repo_root_is_written(self):
        with tempfile.TemporaryDirectory() as directory:
            repo = Path(directory) / "repo"
            metadata = repo / "docs/kb/sources/KEY/metadata.yml"
            with mock.patch.object(scaffold_paper, "REPO_ROOT", repo):
                scaffold_paper.write_if_allowed(
                    metadata, "content\n", force=False)
            self.assertEqual(metadata.read_text(encoding="utf-8"), "content\n")


if __name__ == "__main__":
    unittest.main()
