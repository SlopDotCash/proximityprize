"""Unicode and UTF-8 percent-encoded URL spellings name the same page.

``https://example.com/café`` and ``https://example.com/caf%C3%A9`` are
one URL (the second is the first with its non-ASCII bytes
percent-encoded), as are the query and fragment spellings; the
canonical_url duplicate check folded scheme/host case, default ports,
trailing slashes, trailing-dot hosts, IDNA hosts and percent-encoded
unreserved characters, but let these through as distinct paper pages.
Reserved encodings stay encoded: ``%2F`` is not a path separator.
"""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = "---\nbibkey: {key}\ncanonical_url: {url}\n---\n"


class UnicodePercentCanonicalUrlTests(unittest.TestCase):
    def errors_for(self, urls):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "papers"
            papers.mkdir()
            for i, url in enumerate(urls):
                (papers / f"K{i}.md").write_text(
                    PAGE.format(key=f"K{i}", url=url), encoding="utf-8")
            with mock.patch.object(lint, "REPO_ROOT", root), \
                    mock.patch.object(lint, "PAPERS_DIR", papers), \
                    mock.patch.object(lint, "SOURCES_DIR", root / "sources"):
                return lint.lint_duplicate_canonical_urls()

    def test_unicode_path_is_duplicate(self):
        errors = self.errors_for(
            ["https://example.com/café/paper",
             "https://example.com/caf%C3%A9/paper"])
        self.assertEqual(len(errors), 1, errors)

    def test_unicode_query_and_fragment_are_duplicates(self):
        for urls in (
            ["https://example.com/paper?q=café",
             "https://example.com/paper?q=caf%C3%A9"],
            ["https://example.com/paper#café",
             "https://example.com/paper#caf%C3%A9"],
        ):
            with self.subTest(urls=urls):
                self.assertEqual(len(self.errors_for(urls)), 1)

    def test_reserved_encoding_stays_distinct(self):
        errors = self.errors_for(
            ["https://example.com/a%2Fb", "https://example.com/a/b"])
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
