#!/usr/bin/env python3
"""Two metadata spellings in one source dir must be a lint error.

``lint_source_metadata`` lints every ``metadata.yml``/``metadata.yaml``
spelling it finds, so a key directory carrying both linted clean when
each named the right bibkey -- yet scaffold refuses that state as
ambiguous and review can only point at one of them, so the other
silently drifts.  The duplicate-paper-page check already rejects the
analogous ``Key.md``/``Key.MD`` pair.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))
import lint


class LintDuplicateMetadataTests(unittest.TestCase):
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
                names = [sources / path for path in files]
                if len(names) == 2 and names[0].samefile(names[1]):
                    # A case-insensitive volume cannot store both spellings.
                    # Model its listing while retaining real file reads.
                    iterdir = Path.iterdir

                    def entries(path):
                        return iter(names) if path == names[0].parent else iterdir(path)

                    with mock.patch.object(Path, "iterdir", entries):
                        return lint.lint_source_metadata(reference_keys)
                return lint.lint_source_metadata(reference_keys)

    def test_yml_beside_yaml_is_an_error(self):
        errors = self.lint_sources(
            {"Smith2020/metadata.yml": "bibkey: Smith2020\n",
             "Smith2020/metadata.yaml": "bibkey: Smith2020\n"},
            {"Smith2020"},
        )
        self.assertTrue(any("Duplicate source metadata" in e for e in errors), errors)

    def test_case_variant_spellings_are_an_error(self):
        errors = self.lint_sources(
            {"Smith2020/metadata.yml": "bibkey: Smith2020\n",
             "Smith2020/METADATA.YML": "bibkey: Smith2020\n"},
            {"Smith2020"},
        )
        self.assertTrue(any("Duplicate source metadata" in e for e in errors), errors)

    def test_single_spelling_still_passes(self):
        errors = self.lint_sources(
            {"Smith2020/metadata.yaml": "bibkey: Smith2020\n"},
            {"Smith2020"},
        )
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
