"""Regression tests: paper pages with a non-lowercase .md extension."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

import lint

PAGE = """---
kind: paper
bibkey: {key}
canonical_url: {url}
---

# {key}

## At A Glance

## What ArkLib Uses From This Paper

## Main ArkLib Touchpoints

## Source Access
"""


class LintMdCaseTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.root = Path(self.tmp.name)
        self.papers = self.root / "docs" / "kb" / "papers"
        self.sources = self.root / "docs" / "kb" / "sources"
        self.papers.mkdir(parents=True)
        self.sources.mkdir(parents=True)
        self.patches = [
            mock.patch.object(lint, "REPO_ROOT", self.root),
            mock.patch.object(lint, "PAPERS_DIR", self.papers),
            mock.patch.object(lint, "SOURCES_DIR", self.sources),
        ]
        for patch in self.patches:
            patch.start()

    def tearDown(self):
        for patch in self.patches:
            patch.stop()
        self.tmp.cleanup()

    def test_uppercase_extension_page_is_linted_and_counted(self):
        (self.papers / "Smith2020.MD").write_text(
            PAGE.format(key="Smith2020", url="https://example.org/smith"),
            encoding="utf-8",
        )
        errors, _warnings, page_keys = lint.lint_paper_pages({"Smith2020"})
        self.assertEqual(errors, [])
        self.assertEqual(page_keys, {"Smith2020"})

    def test_uppercase_extension_page_bibkey_mismatch_is_caught(self):
        (self.papers / "Smith2020.Md").write_text(
            PAGE.format(key="WrongKey", url="https://example.org/smith"),
            encoding="utf-8",
        )
        errors, _warnings, _keys = lint.lint_paper_pages({"Smith2020"})
        self.assertTrue(any("bibkey mismatch" in e for e in errors), errors)

    def test_duplicate_canonical_url_across_cases_is_caught(self):
        (self.papers / "A2020.md").write_text(
            PAGE.format(key="A2020", url="https://example.org/same"),
            encoding="utf-8",
        )
        (self.papers / "B2021.MD").write_text(
            PAGE.format(key="B2021", url="https://example.org/same"),
            encoding="utf-8",
        )
        errors = lint.lint_duplicate_canonical_urls()
        self.assertEqual(len(errors), 1, errors)


if __name__ == "__main__":
    unittest.main()
