"""A trailing-dot host is the same host for canonical_url duplicates.

``example.com.`` is the fully-qualified spelling of ``example.com``;
the duplicate check already folds scheme/host case, default ports, and
trailing slashes, but let the trailing-dot spelling through as a
distinct paper page.
"""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = "---\nbibkey: {key}\ncanonical_url: {url}\n---\n"


class TrailingDotTests(unittest.TestCase):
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

    def test_trailing_dot_host_is_duplicate(self):
        errors = self.errors_for(
            ["https://example.com./paper", "https://example.com/paper"])
        self.assertEqual(len(errors), 1, errors)

    def test_distinct_hosts_still_distinct(self):
        self.assertEqual(self.errors_for(
            ["https://example.com./paper", "https://other.example/paper"]), [])


if __name__ == "__main__":
    unittest.main()
