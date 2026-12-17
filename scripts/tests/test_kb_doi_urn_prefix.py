"""A DOI spelled as a URN must not be prefixed again.

BibTeX exports also spell the doi field ``urn:doi:10.x/y``; both
canonical-URL synthesizers (scaffold_paper and review_context) only
stripped ``doi:`` / resolver-URL prefixes, producing the unresolvable
``https://doi.org/urn:doi:10.x/y``.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context
import scaffold_paper


class DoiUrnTests(unittest.TestCase):
    def test_urn_doi_resolves_once(self):
        for doi in ("urn:doi:10.1000/xyz", "URN:DOI:10.1000/xyz"):
            with self.subTest(doi=doi):
                self.assertEqual(
                    scaffold_paper.canonical_url({"doi": doi}),
                    "https://doi.org/10.1000/xyz")
                payload = {"entries": {"K": {"url": "", "doi": doi}}}
                self.assertEqual(
                    review_context.build_external_refs(["K"], payload),
                    ["https://doi.org/10.1000/xyz"])


if __name__ == "__main__":
    unittest.main()
