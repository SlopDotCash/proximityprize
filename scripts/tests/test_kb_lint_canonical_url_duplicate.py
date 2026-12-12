"""Regression: canonical_url duplicates that differ only cosmetically."""
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint

PAGE = "---\nbibkey: {key}\ncanonical_url: {url}\n---\n"


class CanonicalDuplicateTests(unittest.TestCase):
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

    def test_host_case_and_trailing_slash(self):
        errors = self.errors_for(
            ["https://Example.COM/paper/", "https://example.com/paper"])
        self.assertEqual(len(errors), 1, errors)

    def test_scheme_case_default_port_and_root_slash(self):
        errors = self.errors_for(
            ["HTTPS://example.com:443/", "https://example.com"])
        self.assertEqual(len(errors), 1, errors)

    def test_distinct_paths_and_case_still_distinct(self):
        self.assertEqual(self.errors_for(
            ["https://example.com/Paper", "https://example.com/paper"]), [])
        self.assertEqual(self.errors_for(
            ["https://example.com/a", "https://example.com/b"]), [])

    def test_exact_duplicate_still_caught(self):
        self.assertEqual(
            len(self.errors_for(["https://example.com/a"] * 2)), 1)


if __name__ == "__main__":
    unittest.main()
