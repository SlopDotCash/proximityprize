#!/usr/bin/env python3
"""Unicode and punycode spellings of a host are the same canonical_url.

Duplicate detection folded scheme/host case, default ports,
percent-encoding and dot segments, but `https://münchen.de/paper`
and `https://xn--mnchen-3ya.de/paper` -- the same host in its
Unicode and IDNA spellings -- compared as different URLs, so two
pages citing the same paper under each spelling passed as distinct.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import lint


class CanonicalUrlIdnaTests(unittest.TestCase):
    def test_unicode_and_punycode_hosts_match(self):
        self.assertEqual(
            lint._canonical_url_key("https://münchen.de/paper"),
            lint._canonical_url_key("https://xn--mnchen-3ya.de/paper"))

    def test_distinct_hosts_still_differ(self):
        self.assertNotEqual(
            lint._canonical_url_key("https://münchen.de/paper"),
            lint._canonical_url_key("https://example.de/paper"))
        self.assertNotEqual(
            lint._canonical_url_key("https://example.com/Paper"),
            lint._canonical_url_key("https://example.com/paper"))


if __name__ == "__main__":
    unittest.main()
