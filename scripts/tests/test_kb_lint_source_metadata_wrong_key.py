#!/usr/bin/env python3
"""A paper page must point at its own source metadata, not another key's.

lint_paper_pages only checked that the source_metadata target exists
inside the sources tree, so Alpha2020.md pointing at
../sources/Beta2021/metadata.yml passed lint even though the metadata
describes a different paper (its bibkey disagrees with the page).
"""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import lint

PAGE = (
    "---\nkind: paper\nbibkey: Alpha2020\n"
    "source_metadata: {target}\n---\n\n"
    "## At A Glance\n## What ArkLib Uses From This Paper\n"
    "## Main ArkLib Touchpoints\n## Source Access\n"
)


class SourceMetadataWrongKeyTests(unittest.TestCase):
    def lint_page(self, target):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "docs" / "kb" / "papers"
            sources = root / "docs" / "kb" / "sources"
            for key in ("Alpha2020", "Beta2021"):
                metadata = sources / key / "metadata.yml"
                metadata.parent.mkdir(parents=True)
                metadata.write_text(f"bibkey: {key}\n", encoding="utf-8")
            papers.mkdir(parents=True)
            (papers / "Alpha2020.md").write_text(
                PAGE.format(target=target), encoding="utf-8")
            old = (lint.REPO_ROOT, lint.PAPERS_DIR, lint.SOURCES_DIR)
            lint.REPO_ROOT, lint.PAPERS_DIR, lint.SOURCES_DIR = root, papers, sources
            try:
                errors, _warnings, _keys = lint.lint_paper_pages(
                    {"Alpha2020", "Beta2021"})
                return errors
            finally:
                lint.REPO_ROOT, lint.PAPERS_DIR, lint.SOURCES_DIR = old

    def test_other_keys_metadata_is_an_error(self):
        errors = self.lint_page("../sources/Beta2021/metadata.yml")
        self.assertTrue(any("Alpha2020" in e for e in errors), errors)

    def test_own_metadata_passes(self):
        self.assertEqual(
            self.lint_page("../sources/Alpha2020/metadata.yml"), [])


if __name__ == "__main__":
    unittest.main()
