#!/usr/bin/env python3
"""Duplicate canonical_url in source metadata must be caught too.

``lint_duplicate_canonical_urls`` only scanned paper pages, but
scaffold writes the same ``canonical_url`` into
``sources/<key>/metadata.yml`` and some pages carry it only there:
two keys whose metadata named the same URL (or one key's page and
another key's metadata) linted clean, so the duplicate-paper signal
the check exists for slipped through.  A page and its own metadata
naming the same URL is the normal scaffolded state, not a duplicate.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = "---\nbibkey: {key}\ncanonical_url: {url}\n---\n"
META = "bibkey: {key}\ncanonical_url: {url}\n"


class CanonicalMetadataDuplicateTests(unittest.TestCase):
    def errors_for(self, papers, metadata):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers_dir = root / "docs" / "kb" / "papers"
            sources_dir = root / "docs" / "kb" / "sources"
            papers_dir.mkdir(parents=True)
            sources_dir.mkdir(parents=True)
            for key, url in papers.items():
                (papers_dir / f"{key}.md").write_text(
                    PAGE.format(key=key, url=url), encoding="utf-8")
            for key, url in metadata.items():
                key_dir = sources_dir / key
                key_dir.mkdir()
                (key_dir / "metadata.yml").write_text(
                    META.format(key=key, url=url), encoding="utf-8")
            with mock.patch.object(lint, "REPO_ROOT", root), \
                    mock.patch.object(lint, "PAPERS_DIR", papers_dir), \
                    mock.patch.object(lint, "SOURCES_DIR", sources_dir):
                return lint.lint_duplicate_canonical_urls()

    def test_two_metadata_files_same_url_is_a_duplicate(self):
        errors = self.errors_for(
            {},
            {"K1": "https://example.com/paper",
             "K2": "https://EXAMPLE.com/paper/"})
        self.assertEqual(len(errors), 1, errors)

    def test_page_vs_other_keys_metadata_is_a_duplicate(self):
        errors = self.errors_for(
            {"K1": "https://example.com/paper"},
            {"K2": "https://example.com/paper"})
        self.assertEqual(len(errors), 1, errors)

    def test_page_and_own_metadata_same_url_is_not_a_duplicate(self):
        errors = self.errors_for(
            {"K1": "https://example.com/paper"},
            {"K1": "https://example.com/paper/"})
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
