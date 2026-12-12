"""Explicit BibTeX keys resolve case-insensitively in kb CLIs.

BibTeX matches citation keys case-insensitively -- the bib loader
rejects keys differing only by case and the citation extractor folds
case -- but ``review_context --keys smith2020`` and
``scaffold_paper smith2020`` rejected the case variant of the
``Smith2020`` entry as unknown.
"""
import json
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context
import scaffold_paper

ENTRIES = {"Smith2020": {"title": "Paper", "year": "2020"}}


class KeyCaseResolutionTests(unittest.TestCase):
    def test_review_context_canonicalizes_explicit_key(self):
        payload = {"entries": ENTRIES}
        self.assertEqual(
            review_context.validate_explicit_keys(["smith2020"], payload),
            ["Smith2020"])

    def test_review_context_unknown_key_still_rejected(self):
        payload = {"entries": ENTRIES}
        with self.assertRaises(SystemExit):
            review_context.validate_explicit_keys(["Jones2021"], payload)

    def test_inexact_key_with_two_spellings_is_ambiguous(self):
        payload = {"entries": {"Smith2020": {}, "SMITH2020": {}}}
        with self.assertRaisesRegex(SystemExit, "Ambiguous BibTeX key"):
            review_context.validate_explicit_keys(["smith2020"], payload)

    def test_scaffold_canonicalizes_key(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            sources = root / "docs" / "kb" / "sources"
            papers.mkdir(parents=True)
            sources.mkdir(parents=True)
            references = root / "references.json"
            references.write_text(
                json.dumps({"entries": ENTRIES}), encoding="utf-8")
            argv = ["scaffold_paper.py", "smith2020",
                    "--references-json", str(references)]
            with mock.patch.object(sys, "argv", argv), \
                    mock.patch.object(scaffold_paper, "REPO_ROOT", root), \
                    mock.patch.object(scaffold_paper, "PAPERS_DIR", papers), \
                    mock.patch.object(scaffold_paper, "SOURCES_DIR", sources):
                self.assertEqual(scaffold_paper.main(), 0)
            self.assertTrue((papers / "Smith2020.md").is_file())
            self.assertTrue(
                (sources / "Smith2020" / "metadata.yml").is_file())


if __name__ == "__main__":
    unittest.main()
