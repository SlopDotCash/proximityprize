"""External refs must not split the comma-joined shell format."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class CommaUrlTests(unittest.TestCase):
    def test_comma_url_falls_back_to_doi(self):
        payload = {"entries": {"K": {
            "url": "https://example.com/a,b",
            "doi": "10.1000/xyz"}}}
        self.assertEqual(
            review_context.build_external_refs(["K"], payload),
            ["https://doi.org/10.1000/xyz"])

    def test_comma_url_without_doi_dropped(self):
        payload = {"entries": {
            "Bad": {"url": "https://example.com/a,b", "doi": ""},
            "Good": {"url": "https://example.com/paper", "doi": ""}}}
        self.assertEqual(
            review_context.build_external_refs(["Bad", "Good"], payload),
            ["https://example.com/paper"])

    def test_comma_doi_dropped(self):
        payload = {"entries": {"K": {"url": "", "doi": "10.1000/a,b"}}}
        self.assertEqual(review_context.build_external_refs(["K"], payload), [])


if __name__ == "__main__":
    unittest.main()
