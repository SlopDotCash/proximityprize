#!/usr/bin/env python3
"""Two source dirs differing only by case must be a lint error.

``lint_source_metadata`` checked each key directory on its own, so
``Smith2020/`` beside ``smith2020/`` linted clean when references.json
carried both spellings as entries -- yet the pair collides on
case-insensitive filesystems and scaffold refuses to scaffold beside
either spelling.  The duplicate paper-page check already rejects the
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


class LintDuplicateSourceDirTests(unittest.TestCase):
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
                names = [(sources / path).parent for path in files]
                if names[0].samefile(names[1]):
                    # Model two entries on a case-insensitive filesystem.
                    iterdir = Path.iterdir

                    def entries(path):
                        return iter(names) if path == sources else iterdir(path)

                    with mock.patch.object(Path, "iterdir", entries):
                        return lint.lint_source_metadata(reference_keys)
                return lint.lint_source_metadata(reference_keys)

    def test_case_variant_dirs_are_an_error(self):
        errors = self.lint_sources(
            {"Smith2020/metadata.yml": "bibkey: Smith2020\n",
             "smith2020/metadata.yml": "bibkey: smith2020\n"},
            {"Smith2020", "smith2020"},
        )
        self.assertTrue(any("Duplicate source directory" in e for e in errors), errors)

    def test_distinct_dirs_still_pass(self):
        errors = self.lint_sources(
            {"Smith2020/metadata.yml": "bibkey: Smith2020\n",
             "Jones2021/metadata.yml": "bibkey: Jones2021\n"},
            {"Smith2020", "Jones2021"},
        )
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
