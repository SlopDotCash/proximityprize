"""A url field wrapped in \\url{...} must unwrap to the URL itself.

BibTeX exports commonly spell the field ``url = {\\url{https://...}}``;
both canonical-URL synthesizers emitted the literal wrapper as the
paper's canonical/external reference, which resolves nowhere.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context
import scaffold_paper


class UrlWrapperTests(unittest.TestCase):
    def test_url_wrapper_unwrapped(self):
        wrapped = r"\url{https://example.com/paper}"
        self.assertEqual(
            scaffold_paper.canonical_url({"url": wrapped}),
            "https://example.com/paper")
        payload = {"entries": {"K": {"url": wrapped, "doi": ""}}}
        self.assertEqual(
            review_context.build_external_refs(["K"], payload),
            ["https://example.com/paper"])

    def test_plain_url_unchanged(self):
        self.assertEqual(
            scaffold_paper.canonical_url({"url": "https://example.com/x"}),
            "https://example.com/x")


if __name__ == "__main__":
    unittest.main()
