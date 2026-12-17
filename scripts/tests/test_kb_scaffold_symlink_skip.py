"""Regression tests: one symlinked paper page must not abort scaffolding.

``scaffold_missing`` already skips an unsafe BibTeX key with a warning
instead of aborting the whole run; a dangling symlink at one key's paper
path raised ``FileExistsError`` out of the loop the same way, so no later
key ever scaffolded and every rerun failed identically.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

import scaffold_paper


class ScaffoldSymlinkSkipTests(unittest.TestCase):
    def test_symlinked_key_is_skipped_and_later_keys_scaffold(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers, sources = root / "papers", root / "sources"
            papers.mkdir()
            sources.mkdir()
            (papers / "A2020.md").symlink_to(root / "outside.md")
            entries = {"A2020": {"title": "A"}, "B2021": {"title": "B"}}
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                written = scaffold_paper.scaffold_missing(
                    ["A2020", "B2021"], entries)
            self.assertTrue((papers / "B2021.md").is_file())
            self.assertTrue((sources / "B2021" / "metadata.yml").is_file())
            self.assertIn(papers / "B2021.md", written)
            # The symlink target was not created through the link.
            self.assertFalse((root / "outside.md").exists())

    def test_single_key_scaffold_still_refuses_symlink(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers, sources = root / "papers", root / "sources"
            papers.mkdir()
            sources.mkdir()
            (papers / "A2020.md").symlink_to(root / "outside.md")
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                with self.assertRaises(FileExistsError):
                    scaffold_paper.scaffold_key("A2020", {"title": "A"})


if __name__ == "__main__":
    unittest.main()
