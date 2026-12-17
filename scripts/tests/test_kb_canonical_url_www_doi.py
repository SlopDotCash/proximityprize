"""A DOI field spelling the resolver with ``www.`` must canonicalise.

The prefix strip knew ``doi.org`` and ``dx.doi.org`` but not
``www.doi.org``, so ``https://www.doi.org/10.1000/xyz123`` became
the unresolvable ``https://doi.org/https://www.doi.org/10.1000/xyz123``.
"""

import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import common  # noqa: E402


class CanonicalUrlWwwDoiTests(unittest.TestCase):
    def test_www_doi_resolver_url(self):
        self.assertEqual(
            common.canonical_url({"doi": "https://www.doi.org/10.1000/xyz123"}),
            "https://doi.org/10.1000/xyz123")

    def test_bare_www_doi_host(self):
        self.assertEqual(
            common.canonical_url({"doi": "www.doi.org/10.1000/xyz123"}),
            "https://doi.org/10.1000/xyz123")

    def test_existing_spellings_unchanged(self):
        for doi in ("10.1000/xyz123", "doi:10.1000/xyz123",
                    "https://doi.org/10.1000/xyz123",
                    "https://dx.doi.org/10.1000/xyz123"):
            with self.subTest(doi=doi):
                self.assertEqual(
                    common.canonical_url({"doi": doi}),
                    "https://doi.org/10.1000/xyz123")


if __name__ == "__main__":
    unittest.main()
