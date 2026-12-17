"""Regression tests: source metadata not named exactly metadata.yml.

``lint_source_metadata`` globbed only ``*/metadata.yml``, so a metadata
file saved as ``metadata.yaml`` (or ``METADATA.YML``) was never linted --
no scalar check, no BibTeX-key check, no bibkey check -- even when a paper
page's ``source_metadata`` pointed straight at it and
``source_metadata_ok`` accepted it.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

import lint


class LintMetadataYamlTests(unittest.TestCase):
    def lint_sources(self, files, reference_keys):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            sources = root / "docs" / "kb" / "sources"
            for rel, text in files.items():
                path = sources / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(text, encoding="utf-8")
            with mock.patch.object(lint, "REPO_ROOT", root), \
                    mock.patch.object(lint, "SOURCES_DIR", sources):
                return lint.lint_source_metadata(reference_keys)

    def test_metadata_yaml_bibkey_mismatch_is_caught(self):
        errors = self.lint_sources(
            {"Smith2020/metadata.yaml": "bibkey: WrongKey\n"},
            {"Smith2020", "WrongKey"},
        )
        self.assertTrue(any("bibkey mismatch" in e for e in errors), errors)

    def test_uppercase_metadata_yml_is_linted(self):
        errors = self.lint_sources(
            {"Jones2021/METADATA.YML": "bibkey: WrongKey\n"},
            {"Jones2021", "WrongKey"},
        )
        self.assertTrue(any("bibkey mismatch" in e for e in errors), errors)

    def test_metadata_yaml_unknown_key_is_caught(self):
        errors = self.lint_sources(
            {"UNKNOWN99/metadata.yaml": "bibkey: UNKNOWN99\n"},
            {"Smith2020"},
        )
        self.assertTrue(any("UNKNOWN99" in e for e in errors), errors)

    def test_matching_metadata_yaml_passes(self):
        errors = self.lint_sources(
            {"Smith2020/metadata.yaml": "bibkey: Smith2020\n"},
            {"Smith2020"},
        )
        self.assertEqual(errors, [])

    def test_unrelated_yaml_files_are_not_metadata(self):
        errors = self.lint_sources(
            {"Smith2020/notes.yaml": "bibkey: WrongKey\n",
             "Smith2020/metadata.yml": "bibkey: Smith2020\n"},
            {"Smith2020"},
        )
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
