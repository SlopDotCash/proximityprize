"""Scaffolding must not write the paper page if metadata cannot follow.

When ``sources/<key>`` was a regular file squatting where the source
directory belongs, scaffold wrote the paper stub first and only then
failed on the metadata path, leaving a half-scaffolded key that every
rerun reported as skipped while the stub stayed. The parent paths are
now checked before either file is written.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import scaffold_paper


class ScaffoldPartialWriteTests(unittest.TestCase):
    def test_file_squatting_on_source_dir_writes_nothing(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "papers"
            sources = root / "sources"
            papers.mkdir()
            sources.mkdir()
            (sources / "K").write_text("squat\n", encoding="utf-8")
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                with self.assertRaises(FileExistsError):
                    scaffold_paper.scaffold_key(
                        "K", {"title": "Paper", "year": "2020"})
            self.assertFalse((papers / "K.md").exists())

    def test_normal_scaffold_still_writes_both(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "papers"
            sources = root / "sources"
            papers.mkdir()
            sources.mkdir()
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                written = scaffold_paper.scaffold_key(
                    "K", {"title": "Paper", "year": "2020"})
            self.assertEqual(len(written), 2)
            self.assertTrue((papers / "K.md").is_file())
            self.assertTrue((sources / "K" / "metadata.yml").is_file())


if __name__ == "__main__":
    unittest.main()
