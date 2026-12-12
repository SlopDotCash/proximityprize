"""Non-string url/doi fields must not stringify into published links.

canonical_url stringified whatever the entry held, so a malformed
references payload with ``"url": null`` published the link ``None``
and ``"doi": true`` published ``https://doi.org/True`` instead of
falling through to the other field or to no reference.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from common import canonical_url


class CanonicalUrlNonStringTests(unittest.TestCase):
    def test_non_string_fields_are_absent(self):
        self.assertEqual(canonical_url({"url": None}), "")
        self.assertEqual(canonical_url({"doi": None}), "")
        self.assertEqual(canonical_url({"url": 123, "doi": True}), "")
        self.assertEqual(canonical_url({"url": ["https://example.com"]}), "")

    def test_non_string_url_falls_through_to_doi(self):
        self.assertEqual(
            canonical_url({"url": None, "doi": "10.1000/xyz"}),
            "https://doi.org/10.1000/xyz")

    def test_string_fields_unchanged(self):
        self.assertEqual(
            canonical_url({"url": "https://example.com/paper"}),
            "https://example.com/paper")
        self.assertEqual(
            canonical_url({"doi": "doi:10.1000/xyz"}),
            "https://doi.org/10.1000/xyz")


if __name__ == "__main__":
    unittest.main()
