"""Percent-encoded unreserved chars and dot segments name the same URL.

``%7Euser`` is ``~user``, ``/a/./b`` and ``/a/c/../b`` are ``/a/b``,
and percent-hex case (``%2f`` vs ``%2F``) is insignificant; the
canonical_url duplicate check already folds scheme/host case, default
ports, trailing slashes, and trailing-dot hosts, but let these
spellings through as distinct paper pages. Reserved encodings stay
encoded: ``%2F`` is not a path separator.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = "---\nbibkey: {key}\ncanonical_url: {url}\n---\n"


class PercentDotCanonicalUrlTests(unittest.TestCase):
    def errors_for(self, urls):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            papers = root / "papers"
            papers.mkdir()
            for i, url in enumerate(urls):
                (papers / f"K{i}.md").write_text(
                    PAGE.format(key=f"K{i}", url=url), encoding="utf-8")
            with mock.patch.object(lint, "REPO_ROOT", root), \
                    mock.patch.object(lint, "PAPERS_DIR", papers):
                return lint.lint_duplicate_canonical_urls()

    def test_percent_encoded_unreserved_is_duplicate(self):
        errors = self.errors_for(
            ["https://example.com/%7Euser/paper",
             "https://example.com/~user/paper"])
        self.assertEqual(len(errors), 1, errors)

    def test_encoded_host_and_trailing_dot_are_duplicates(self):
        errors = self.errors_for(
            ["https://%45xample.com%2e/paper", "https://example.com/paper"])
        self.assertEqual(len(errors), 1, errors)

    def test_dot_segments_are_duplicates(self):
        for variant in ("https://example.com/a/./b",
                        "https://example.com/a/c/../b",
                        "https://example.com/a/%2e/b",
                        "https://example.com/a//../b"):
            with self.subTest(variant=variant):
                errors = self.errors_for(
                    [variant, "https://example.com/a/b"])
                self.assertEqual(len(errors), 1, errors)

    def test_percent_hex_case_is_duplicate(self):
        errors = self.errors_for(
            ["https://example.com/a%2fb", "https://example.com/a%2Fb"])
        self.assertEqual(len(errors), 1, errors)

    def test_encoded_slash_is_not_a_separator(self):
        self.assertEqual(self.errors_for(
            ["https://example.com/a%2Fb", "https://example.com/a/b"]), [])


if __name__ == "__main__":
    unittest.main()
