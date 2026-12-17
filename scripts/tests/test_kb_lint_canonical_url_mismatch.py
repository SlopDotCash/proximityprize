#!/usr/bin/env python3
"""A page and its own metadata must name the same canonical_url.

Scaffold writes one canonical_url into both the paper page and
``sources/<key>/metadata.yml``.  The duplicate check judged URLs only
across distinct BibTeX keys, so a page naming one paper and its own
metadata naming a different one linted clean: the two records for a
single key disagreed about which paper the key is, and whichever a
reader followed could be the wrong paper.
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


class CanonicalUrlMismatchTests(unittest.TestCase):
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

    def test_page_and_own_metadata_disagreeing_is_an_error(self):
        errors = self.errors_for(
            {"K1": "https://example.com/paper-a"},
            {"K1": "https://example.com/paper-b"})
        self.assertEqual(len(errors), 1, errors)
        self.assertIn("K1", errors[0])

    def test_equivalent_spellings_are_not_a_mismatch(self):
        errors = self.errors_for(
            {"K1": "https://example.com/paper"},
            {"K1": "https://EXAMPLE.com/paper/"})
        self.assertEqual(errors, [])

    def test_url_on_one_side_only_is_not_a_mismatch(self):
        self.assertEqual(
            self.errors_for({"K1": "https://example.com/paper"}, {}), [])
        self.assertEqual(
            self.errors_for({}, {"K1": "https://example.com/paper"}), [])


if __name__ == "__main__":
    unittest.main()
