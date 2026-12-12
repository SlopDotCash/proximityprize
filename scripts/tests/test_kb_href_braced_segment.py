#!/usr/bin/env python3
"""\\href with a braced segment in the URL still unwraps.

The href unwrap required a brace-free URL, so a field like
`\\href{https://example.com/a{b}}{text}` was emitted literally as
the canonical URL. Brace-balanced scanning unwraps it like the
plain form.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import canonical_url


class HrefBracedSegmentTests(unittest.TestCase):
    def test_href_url_with_braced_segment(self):
        self.assertEqual(
            canonical_url(
                {"url": r"\href{https://example.com/a{b}}{text}"}),
            "https://example.com/a{b}")

    def test_plain_href_unchanged(self):
        self.assertEqual(
            canonical_url({"url": r"\href{https://example.com/x}{the {paper}}"}),
            "https://example.com/x")
        self.assertEqual(
            canonical_url({"url": "https://example.com/x"}),
            "https://example.com/x")


if __name__ == "__main__":
    unittest.main()
