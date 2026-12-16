"""A comma in an external URL must not split the shell-format line.

``emit_shell`` comma-joins ``external_refs=`` and keys are already refused
a comma for that reason (``_unemittable_key``), but an external URL carrying
a literal comma (``?a=1,b=2``, or a DOI suffix) was emitted verbatim, so a
consumer splitting the line on commas recovered two refs, the second a
bogus fragment. The comma is percent-encoded instead; ``%2C`` names the
same resource.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import review_context


class CommaUrlTests(unittest.TestCase):
    def test_comma_in_url_is_percent_encoded(self):
        payload = {"entries": {"K": {
            "url": "https://example.com/paper?a=1,b=2", "doi": ""}}}
        self.assertEqual(
            review_context.build_external_refs(["K"], payload),
            ["https://example.com/paper?a=1%2Cb=2"])

    def test_comma_in_doi_is_percent_encoded(self):
        payload = {"entries": {"K": {"url": "", "doi": "10.1000/a,b"}}}
        self.assertEqual(
            review_context.build_external_refs(["K"], payload),
            ["https://doi.org/10.1000/a%2Cb"])

    def test_plain_url_unchanged(self):
        payload = {"entries": {"K": {
            "url": "https://example.com/paper", "doi": "10.1000/xyz"}}}
        self.assertEqual(
            review_context.build_external_refs(["K"], payload),
            ["https://example.com/paper"])


if __name__ == "__main__":
    unittest.main()
