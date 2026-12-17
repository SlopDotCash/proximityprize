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

    def test_existing_yaml_is_linked_and_force_keeps_its_spelling(self):
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            metadata = sources / "K" / "metadata.YAML"
            metadata.parent.mkdir(parents=True)
            metadata.write_text("existing", encoding="utf-8")
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                written = scaffold_paper.scaffold_key("K", {})
                self.assertEqual(written, [papers / "K.md"])
                page = written[0].read_text(encoding="utf-8")
                self.assertIn("../sources/K/metadata.YAML", page)
                self.assertNotIn("../sources/K/metadata.yml", page)
                self.assertEqual(metadata.read_text(encoding="utf-8"), "existing")
                self.assertIn(metadata, scaffold_paper.scaffold_key("K", {}, force=True))
                self.assertEqual(list(metadata.parent.iterdir()), [metadata])

    def test_variant_directory_is_refused_before_any_file_is_written(self):
        with tempfile.TemporaryDirectory() as tmp:
            papers = Path(tmp) / "papers"
            sources = Path(tmp) / "sources"
            (sources / "K" / "metadata.yaml").mkdir(parents=True)
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                with self.assertRaises(FileExistsError):
                    scaffold_paper.scaffold_key("K", {})
            self.assertFalse(papers.exists())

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
