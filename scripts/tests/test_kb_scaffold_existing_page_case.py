"""Tests for scaffolding when a differently-cased page already exists."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldExistingPageCaseTests(unittest.TestCase):
    def test_uppercase_md_page_is_not_duplicated(self):
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            papers.mkdir()
            sources.mkdir()
            (papers / "K.MD").write_text("existing\n", encoding="utf-8")
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                written = scaffold_paper.scaffold_key("K", {"title": "T"})
            self.assertEqual(
                sorted(p.name for p in papers.iterdir()), ["K.MD"]
            )
            self.assertNotIn(papers / "K.md", written)

    def test_missing_page_is_still_scaffolded(self):
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            papers.mkdir()
            sources.mkdir()
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                scaffold_paper.scaffold_key("K", {"title": "T"})
            self.assertTrue((papers / "K.md").exists())


if __name__ == "__main__":
    unittest.main()
