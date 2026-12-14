"""A DOI spelled in the url field canonicalises to the resolver.

Exports put ``doi:10.1000/xyz`` (or ``urn:doi:...`` / ``doi.org/...``)
in the url field instead of the doi field; canonical_url returned it
verbatim, so the paper page linked a ``doi:`` scheme no browser
resolves instead of ``https://doi.org/10.1000/xyz``.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import common  # noqa: E402


class CanonicalUrlDoiInUrlFieldTests(unittest.TestCase):
    def test_doi_spellings_in_url_field_resolve(self):
        for url in (
            "doi:10.1000/xyz",
            "doi: 10.1000/xyz",
            "urn:doi:10.1000/xyz",
            "doi.org/10.1000/xyz",
            "www.doi.org/10.1000/xyz",
            "https://dx.doi.org/10.1000/xyz",
        ):
            self.assertEqual(
                common.canonical_url({"url": url}),
                "https://doi.org/10.1000/xyz", url)

    def test_ordinary_url_unchanged(self):
        self.assertEqual(
            common.canonical_url({"url": "https://example.com/doi.org/x"}),
            "https://example.com/doi.org/x")
        self.assertEqual(
            common.canonical_url({"url": "https://doi.org/10.1000/xyz"}),
            "https://doi.org/10.1000/xyz")

    def test_prefix_only_url_falls_through_to_doi(self):
        self.assertEqual(
            common.canonical_url({"url": "doi:", "doi": "10.1000/xyz"}),
            "https://doi.org/10.1000/xyz")
        self.assertEqual(common.canonical_url({"url": "doi.org/"}), "")


if __name__ == "__main__":
    unittest.main()
