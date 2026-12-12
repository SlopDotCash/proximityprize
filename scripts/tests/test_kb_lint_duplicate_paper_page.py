#!/usr/bin/env python3
"""Two paper pages for one key (Key.md beside Key.MD) are a lint error.

Lint accepts either extension spelling, and scaffold refuses to
create a page beside a case-variant, but a tree already containing
both spellings linted clean: two pages claim the same bibkey, and
which one a reader or generator picks is filesystem-dependent
(they collide outright on case-insensitive filesystems).
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = """---
kind: paper
bibkey: Smith2020
source_metadata: ../sources/Smith2020/metadata.yml
---

## At A Glance

## What ArkLib Uses From This Paper

## Main ArkLib Touchpoints

## Source Access
"""


class DuplicatePaperPageTests(unittest.TestCase):
    def run_lint(self, root):
        old = (lint.REPO_ROOT, lint.PAPERS_DIR, lint.SOURCES_DIR)
        lint.REPO_ROOT = root
        lint.PAPERS_DIR = root / "docs" / "kb" / "papers"
        lint.SOURCES_DIR = root / "docs" / "kb" / "sources"
        try:
            return lint.lint_paper_pages({"Smith2020"})[0]
        finally:
            lint.REPO_ROOT, lint.PAPERS_DIR, lint.SOURCES_DIR = old

    def test_case_variant_extension_duplicate_is_an_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            papers.mkdir(parents=True)
            (papers / "Smith2020.md").write_text(PAGE, encoding="utf-8")
            (papers / "Smith2020.MD").write_text(PAGE, encoding="utf-8")
            meta = root / "docs" / "kb" / "sources" / "Smith2020" / "metadata.yml"
            meta.parent.mkdir(parents=True)
            meta.write_text("bibkey: Smith2020\n", encoding="utf-8")
            names = [papers / "Smith2020.md", papers / "Smith2020.MD"]
            if names[0].samefile(names[1]):
                # A case-insensitive volume cannot physically store the
                # two entries, so model their directory listing.
                with mock.patch.object(lint, "paper_page_paths", return_value=names):
                    errors = self.run_lint(root)
            else:
                errors = self.run_lint(root)
            self.assertTrue(
                any("Duplicate paper page" in e for e in errors), errors)

    def test_single_page_unchanged(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            papers.mkdir(parents=True)
            (papers / "Smith2020.md").write_text(PAGE, encoding="utf-8")
            meta = root / "docs" / "kb" / "sources" / "Smith2020" / "metadata.yml"
            meta.parent.mkdir(parents=True)
            meta.write_text("bibkey: Smith2020\n", encoding="utf-8")
            self.assertEqual(self.run_lint(root), [])


if __name__ == "__main__":
    unittest.main()
