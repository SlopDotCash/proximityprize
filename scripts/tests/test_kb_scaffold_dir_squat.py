"""Regression tests: a directory squatting on a scaffold path is not 'present'."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldDirSquatTests(unittest.TestCase):
    def run_scaffold(self, setup, fn):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers, sources = root / "papers", root / "sources"
            papers.mkdir(); sources.mkdir()
            setup(papers, sources)
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                 mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                return fn(papers, sources)

    def test_directory_on_paper_path_raises(self):
        def setup(papers, sources):
            (papers / "K.md").mkdir()
        def fn(papers, sources):
            with self.assertRaises(FileExistsError):
                scaffold_paper.scaffold_key("K", {"title": "T"})
        self.run_scaffold(setup, fn)

    def test_directory_on_metadata_path_raises(self):
        def setup(papers, sources):
            (sources / "K" / "metadata.yml").mkdir(parents=True)
        def fn(papers, sources):
            with self.assertRaises(FileExistsError):
                scaffold_paper.scaffold_key("K", {"title": "T"})
        self.run_scaffold(setup, fn)

    def test_all_missing_skips_squatted_key_and_continues(self):
        def setup(papers, sources):
            (papers / "A.md").mkdir()
        def fn(papers, sources):
            written = scaffold_paper.scaffold_missing(
                ["A", "B"], {"A": {"title": "T"}, "B": {"title": "T"}})
            self.assertTrue((papers / "B.md").is_file())
            return written
        self.run_scaffold(setup, fn)

    def test_normal_scaffold_still_works(self):
        def fn(papers, sources):
            written = scaffold_paper.scaffold_key("K", {"title": "T"})
            self.assertEqual(len(written), 2)
            self.assertTrue((papers / "K.md").is_file())
        self.run_scaffold(lambda p, s: None, fn)


if __name__ == "__main__":
    unittest.main()
