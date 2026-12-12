#!/usr/bin/env python3
"""A non-UTF-8 paper page or metadata file is a lint error, not a crash.

lint read pages and metadata with strict UTF-8, so one stray byte
(e.g. a Latin-1 accent saved by an editor) aborted the whole lint
run with a UnicodeDecodeError traceback and no other page was
checked. Sibling kb tools already degrade per-file (citation
extraction reads with errors="replace"; check_generated reports
unreadable generated files as stale).
"""
import sys
import tempfile
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

GOOD_PAGE = """---
kind: paper
bibkey: Smith2020
source_metadata: ../sources/Smith2020/metadata.yml
---

## At A Glance

## What ArkLib Uses From This Paper

## Main ArkLib Touchpoints

## Source Access
"""


class LintNonUtf8Tests(unittest.TestCase):
    def run_lint(self, root):
        old = (lint.REPO_ROOT, lint.PAPERS_DIR, lint.SOURCES_DIR)
        lint.REPO_ROOT = root
        lint.PAPERS_DIR = root / "docs" / "kb" / "papers"
        lint.SOURCES_DIR = root / "docs" / "kb" / "sources"
        try:
            errors, warnings, page_keys = lint.lint_paper_pages({"Smith2020"})
            errors += lint.lint_duplicate_canonical_urls()
            errors += lint.lint_source_metadata({"Smith2020"})
            return errors, page_keys
        finally:
            lint.REPO_ROOT, lint.PAPERS_DIR, lint.SOURCES_DIR = old

    def test_non_utf8_page_is_an_error_and_other_pages_still_lint(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            papers.mkdir(parents=True)
            (papers / "Smith2020.md").write_text(GOOD_PAGE, encoding="utf-8")
            (papers / "Broken2021.md").write_bytes(b"---\nbibkey: Broken2021\n---\ncaf\xe9\n")
            meta = root / "docs" / "kb" / "sources" / "Smith2020" / "metadata.yml"
            meta.parent.mkdir(parents=True)
            meta.write_text("bibkey: Smith2020\n", encoding="utf-8")
            errors, page_keys = self.run_lint(root)
            self.assertTrue(
                any("Broken2021.md" in e and "UTF-8" in e for e in errors), errors)
            self.assertIn("Smith2020", page_keys)
            self.assertFalse(any("Smith2020.md" in e for e in errors), errors)

    def test_non_utf8_metadata_is_an_error(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            meta = root / "docs" / "kb" / "sources" / "Smith2020" / "metadata.yml"
            meta.parent.mkdir(parents=True)
            meta.write_bytes(b"bibkey: Smith2020\nnotes: caf\xe9\n")
            errors, _ = self.run_lint(root)
            self.assertTrue(
                any("metadata.yml" in e and "UTF-8" in e for e in errors), errors)


if __name__ == "__main__":
    unittest.main()
