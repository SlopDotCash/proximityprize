import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))

from common import canonical_url


class CanonicalUrlWwwSchemeTests(unittest.TestCase):
    def test_www_url_gains_https_scheme(self):
        self.assertEqual(
            canonical_url({"url": "www.example.com/paper"}),
            "https://www.example.com/paper",
        )

    def test_uppercase_www_url_gains_https_scheme(self):
        self.assertEqual(
            canonical_url({"url": "WWW.example.com/paper"}),
            "https://WWW.example.com/paper",
        )

    def test_schemed_url_is_unchanged(self):
        self.assertEqual(
            canonical_url({"url": "https://www.example.com/paper"}),
            "https://www.example.com/paper",
        )


if __name__ == "__main__":
    unittest.main()
