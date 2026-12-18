"""A bare-host url field gains the https scheme, like the www. form.

``www.example.com/paper`` already canonicalised to an absolute URL, but
``arxiv.org/abs/...`` was returned verbatim: a relative link that
resolves under the kb page instead of at the reference.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

from common import canonical_url  # noqa: E402


class CanonicalUrlBareHostTests(unittest.TestCase):
    def test_bare_host_gains_https_scheme(self):
        for url, expected in (
                ("arxiv.org/abs/2401.00001",
                 "https://arxiv.org/abs/2401.00001"),
                ("example.com/paper", "https://example.com/paper"),
                ("sub.example.co.uk/paper?x=1",
                 "https://sub.example.co.uk/paper?x=1"),
                ("example.de/paper", "https://example.de/paper")):
            with self.subTest(url=url):
                self.assertEqual(canonical_url({"url": url}), expected)

    def test_relative_and_schemed_urls_unchanged(self):
        for url in ("papers/foo.html", "https://example.com/paper",
                    "http://example.com/paper"):
            with self.subTest(url=url):
                self.assertEqual(canonical_url({"url": url}), url)


if __name__ == "__main__":
    unittest.main()
