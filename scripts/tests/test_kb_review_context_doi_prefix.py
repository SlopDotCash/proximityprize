#!/usr/bin/env python3
"""A DOI field that already carries a resolver prefix must not be prefixed again.

BibTeX exports commonly spell the doi field as ``doi:10.x/y`` or as a full
``https://doi.org/10.x/y`` URL. build_external_refs unconditionally prepended
``https://doi.org/``, producing the unresolvable
``https://doi.org/https://doi.org/10.x/y`` (or ``.../doi:10.x/y``) as the
review's external reference.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class DoiPrefixTests(unittest.TestCase):
    def refs(self, doi):
        payload = {"entries": {"K": {"url": "", "doi": doi}}}
        return review_context.build_external_refs(["K"], payload)

    def test_prefixed_doi_spellings_resolve_once(self):
        for doi in (
            "10.1000/xyz",
            "doi:10.1000/xyz",
            "DOI: 10.1000/xyz",
            "https://doi.org/10.1000/xyz",
            "http://dx.doi.org/10.1000/xyz",
            "doi.org/10.1000/xyz",
        ):
            with self.subTest(doi=doi):
                self.assertEqual(self.refs(doi), ["https://doi.org/10.1000/xyz"])


if __name__ == "__main__":
    unittest.main()
