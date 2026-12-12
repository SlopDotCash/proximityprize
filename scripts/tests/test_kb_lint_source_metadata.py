"""Tests for KB source metadata: target validation and BibTeX key identity.

Source metadata must belong to a known BibTeX key, like paper pages do.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class SourceMetadataTests(unittest.TestCase):
    def test_only_regular_files_inside_sources_tree_pass(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sources = root / "sources"
            metadata = sources / "ABF26" / "metadata.yml"
            metadata.parent.mkdir(parents=True)
            metadata.write_text("bibkey: ABF26\n", encoding="utf-8")
            outside = root / "outside.yml"
            outside.write_text("bibkey: ABF26\n", encoding="utf-8")
            original = lint.SOURCES_DIR
            lint.SOURCES_DIR = sources
            try:
                self.assertTrue(lint.source_metadata_ok(metadata))
                self.assertFalse(lint.source_metadata_ok(outside))
                self.assertFalse(lint.source_metadata_ok(sources))
                self.assertFalse(lint.source_metadata_ok(sources / "ABF26" / "missing.yml"))
            finally:
                lint.SOURCES_DIR = original


class SourceMetadataLintTest(unittest.TestCase):
    def lint_sources(self, files, reference_keys):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sources = root / "docs" / "kb" / "sources"
            for key, text in files.items():
                metadata = sources / key / "metadata.yml"
                metadata.parent.mkdir(parents=True)
                metadata.write_text(text, encoding="utf-8")
            old_root, old_sources = lint.REPO_ROOT, lint.SOURCES_DIR
            lint.REPO_ROOT, lint.SOURCES_DIR = root, sources
            try:
                return lint.lint_source_metadata(reference_keys)
            finally:
                lint.REPO_ROOT, lint.SOURCES_DIR = old_root, old_sources

    def test_unknown_source_key_is_an_error(self):
        errors = self.lint_sources(
            {"UNKNOWN99": "bibkey: UNKNOWN99\nsource_kind: bibliography-only\n"},
            {"Known2020"},
        )
        self.assertTrue(any("UNKNOWN99" in error for error in errors), errors)

    def test_bibkey_mismatch_is_an_error(self):
        errors = self.lint_sources(
            {"Known2020": "bibkey: Other2021\nsource_kind: bibliography-only\n"},
            {"Known2020", "Other2021"},
        )
        self.assertTrue(any("Known2020" in error for error in errors), errors)

    def test_missing_bibkey_is_an_error(self):
        errors = self.lint_sources(
            {"Known2020": "source_kind: bibliography-only\n"},
            {"Known2020"},
        )
        self.assertTrue(any("Known2020" in error for error in errors), errors)

    def test_matching_quoted_bibkey_passes(self):
        errors = self.lint_sources(
            {"Known2020": 'bibkey: "Known2020" # scaffolded\nsource_kind: eprint\n'},
            {"Known2020"},
        )
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
