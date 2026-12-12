#!/usr/bin/env python3
"""Single-key scaffold CLI failures must exit cleanly, not traceback.

``scaffold_missing`` already catches per-key ``FileExistsError`` and
``load_entries`` raises a named ``ValueError`` for a malformed export,
but ``main`` let both escape: scaffolding one key over a squatting
directory (or with a malformed references.json) dumped a Python
traceback instead of the one-line refusal the other kb CLIs give.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import scaffold_paper


class ScaffoldCliCleanExitTests(unittest.TestCase):
    def run_main(self, tmp, references_text, key="K"):
        root = Path(tmp)
        references = root / "references.json"
        references.write_text(references_text, encoding="utf-8")
        argv = ["scaffold_paper.py", key,
                "--references-json", str(references),
                "--bib", str(root / "refs.bib")]
        with mock.patch.object(sys, "argv", argv), \
                mock.patch.object(scaffold_paper, "PAPERS_DIR", root / "papers"), \
                mock.patch.object(scaffold_paper, "SOURCES_DIR", root / "sources"):
            return scaffold_paper.main()

    def test_malformed_entries_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(SystemExit) as caught:
                self.run_main(tmp, '{"entries": ["K"]}')
            self.assertIn("entries", str(caught.exception))

    def test_invalid_json_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(SystemExit):
                self.run_main(tmp, "not json")

    def test_deeply_nested_json_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            with self.assertRaises(SystemExit):
                self.run_main(tmp, "[" * 2000 + "]" * 2000)

    def test_force_refuses_linked_metadata_before_writing_page(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "papers"
            sources = root / "sources"
            metadata = sources / "K" / "metadata.yml"
            metadata.parent.mkdir(parents=True)
            original = root / "notes"
            original.write_text("original", encoding="utf-8")
            metadata.hardlink_to(original)
            with mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                with self.assertRaises(FileExistsError):
                    scaffold_paper.scaffold_key("K", {"title": "Test"}, force=True)
            self.assertFalse((papers / "K.md").exists())
            self.assertEqual(original.read_text(encoding="utf-8"), "original")

    def test_squatting_directory_exits_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            (Path(tmp) / "papers" / "K.md").mkdir(parents=True)
            with self.assertRaises(SystemExit) as caught:
                self.run_main(tmp, '{"entries": {"K": {"title": "T"}}}')
            self.assertIn("Refusing", str(caught.exception))


if __name__ == "__main__":
    unittest.main()
