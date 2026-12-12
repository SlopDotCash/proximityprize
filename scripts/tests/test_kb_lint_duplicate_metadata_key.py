"""Duplicate keys in source metadata must fail kb lint.

Paper frontmatter already reports a repeated key, but source metadata
silently kept the last value: a stale first `bibkey` hidden by a correct
second one passed lint, while other YAML readers may take either value.
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint


class DuplicateMetadataKeyTests(unittest.TestCase):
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

    def test_duplicate_bibkey_is_an_error_even_if_last_matches(self):
        errors = self.lint_sources(
            {
                "Known2020": (
                    "bibkey: Other2021\n"
                    "bibkey: Known2020\n"
                    "source_kind: bibliography-only\n"
                )
            },
            {"Known2020", "Other2021"},
        )
        self.assertTrue(
            any("Duplicate metadata key 'bibkey'" in error for error in errors),
            errors,
        )

    def test_unique_keys_pass(self):
        errors = self.lint_sources(
            {"Known2020": "bibkey: Known2020\nsource_kind: eprint\n"},
            {"Known2020"},
        )
        self.assertEqual(errors, [])

    def test_duplicate_bibkey_is_reported(self):
        errors = []
        fields = lint.parse_metadata_fields(
            ["bibkey: Wrong2020", "bibkey: Right2020"],
            errors, "docs/kb/sources/Right2020/metadata.yml")
        self.assertEqual(fields["bibkey"], "Right2020")
        self.assertEqual(len(errors), 1)
        self.assertIn("Duplicate metadata key 'bibkey'", errors[0])

    def test_distinct_keys_report_nothing(self):
        errors = []
        fields = lint.parse_metadata_fields(
            ["bibkey: Right2020", "title: A Paper"], errors, "metadata.yml")
        self.assertEqual(fields, {"bibkey": "Right2020", "title": "A Paper"})
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
