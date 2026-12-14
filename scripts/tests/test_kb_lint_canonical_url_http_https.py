"""canonical_url duplicates across the http/https spellings.

Two pages naming one paper as ``http://arxiv.org/abs/...`` and
``https://arxiv.org/abs/...`` are duplicates; the duplicate check
folded scheme case and default ports but kept http and https apart,
so the pair linted clean.
"""

import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint  # noqa: E402

PAGE = "---\nbibkey: {key}\ncanonical_url: {url}\n---\n"


class HttpHttpsCanonicalUrlTests(unittest.TestCase):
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

    def test_http_and_https_are_duplicates(self):
        errors = self.errors_for(
            ["http://arxiv.org/abs/1234.5678",
             "https://arxiv.org/abs/1234.5678"])
        self.assertEqual(len(errors), 1, errors)

    def test_default_port_spellings_are_duplicates(self):
        errors = self.errors_for(
            ["http://example.com:80/paper", "https://example.com/paper"])
        self.assertEqual(len(errors), 1, errors)

    def test_non_default_ports_stay_distinct(self):
        errors = self.errors_for(
            ["http://example.com:8080/paper",
             "https://example.com:8080/paper"])
        self.assertEqual(errors, [])
        errors = self.errors_for(
            ["http://example.com/paper", "https://example.com/other"])
        self.assertEqual(errors, [])


if __name__ == "__main__":
    unittest.main()
