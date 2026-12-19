"""canonical_url only emits web references.

A url field carrying a non-web scheme (``javascript:``, ``data:``,
``file:``) or a bare relative path was returned verbatim and published
as the entry's external link; it must fall back to the DOI instead,
while http/https, www, and protocol-relative URLs stay usable.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

from common import canonical_url


class CanonicalUrlSchemeTests(unittest.TestCase):
    def test_non_web_scheme_falls_back_to_doi(self):
        for url in ("javascript:alert(1)", "data:text/html,hi",
                    "file:///etc/passwd", "ftp://example.com/paper",
                    "/papers/local.pdf", "papers/local.pdf"):
            with self.subTest(url=url):
                self.assertEqual(
                    canonical_url({"url": url, "doi": "10.1000/xyz"}),
                    "https://doi.org/10.1000/xyz",
                )

    def test_non_web_scheme_without_doi_is_empty(self):
        self.assertEqual(canonical_url({"url": "javascript:alert(1)"}), "")

    def test_web_urls_still_work(self):
        self.assertEqual(
            canonical_url({"url": "https://example.com/paper"}),
            "https://example.com/paper")
        self.assertEqual(
            canonical_url({"url": "http://example.com/paper"}),
            "http://example.com/paper")
        self.assertEqual(
            canonical_url({"url": "//example.com/paper"}),
            "https://example.com/paper")
        self.assertEqual(
            canonical_url({"url": "www.example.com/paper"}),
            "https://www.example.com/paper")


if __name__ == "__main__":
    unittest.main()
