import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import scaffold_paper


class ScaffoldDoiTests(unittest.TestCase):
    def test_doi_only_entry_gets_canonical_url(self):
        entry = {"title": "T", "year": "2020", "doi": "10.1000/xyz"}
        self.assertIn(
            'canonical_url: "https://doi.org/10.1000/xyz"',
            scaffold_paper.build_paper_template("K", entry))
        self.assertIn(
            'canonical_url: "https://doi.org/10.1000/xyz"',
            scaffold_paper.build_metadata_template("K", entry))

    def test_doi_prefix_spellings_not_doubled(self):
        for doi in ("doi:10.1000/xyz", "https://doi.org/10.1000/xyz"):
            self.assertEqual(
                scaffold_paper.canonical_url({"doi": doi}),
                "https://doi.org/10.1000/xyz")

    def test_url_wins_and_missing_stays_missing(self):
        self.assertEqual(
            scaffold_paper.canonical_url(
                {"url": "https://x.example", "doi": "10.1000/xyz"}),
            "https://x.example")
        self.assertEqual(scaffold_paper.canonical_url({"title": "T"}), "")
        self.assertNotIn(
            "canonical_url",
            scaffold_paper.build_paper_template("K", {"title": "T"}))


if __name__ == "__main__":
    unittest.main()
