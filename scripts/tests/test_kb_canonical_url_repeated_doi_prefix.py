import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import common


class RepeatedDoiPrefixTests(unittest.TestCase):
    def test_stacked_doi_prefixes_are_all_stripped(self):
        for doi in (
            "doi:doi:10.1000/xyz",
            "https://doi.org/doi:10.1000/xyz",
            "doi:https://doi.org/10.1000/xyz",
            "urn:doi:doi:10.1000/xyz",
            "DOI: https://dx.doi.org/doi:10.1000/xyz",
        ):
            self.assertEqual(
                common.canonical_url({"doi": doi}),
                "https://doi.org/10.1000/xyz")

    def test_single_and_bare_doi_spellings_still_work(self):
        for doi in ("10.1000/xyz", "doi:10.1000/xyz",
                    "https://doi.org/10.1000/xyz"):
            self.assertEqual(
                common.canonical_url({"doi": doi}),
                "https://doi.org/10.1000/xyz")

    def test_prefix_only_doi_stays_missing(self):
        self.assertEqual(common.canonical_url({"doi": "doi:doi:"}), "")


if __name__ == "__main__":
    unittest.main()
