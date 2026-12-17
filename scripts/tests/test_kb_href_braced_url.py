"""\\href-wrapped and brace-protected url/doi fields must unwrap.

BibTeX exports also spell the field ``url = {\\href{https://...}{paper}}``
and protect values with an extra brace layer (``url = {{https://...}}``,
``doi = {{10.x/y}}``), which the bib parser preserves as a leading
``{``. Both canonical-URL synthesizers emitted those wrappers
literally, producing references that resolve nowhere -- the same
failure the ``\\url{...}`` unwrap already fixes for that spelling.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import review_context
import scaffold_paper


class HrefBracedUrlTests(unittest.TestCase):
    def check(self, entry, expected):
        self.assertEqual(scaffold_paper.canonical_url(entry), expected)
        payload = {"entries": {"K": entry}}
        self.assertEqual(
            review_context.build_external_refs(["K"], payload), [expected])

    def test_href_wrapper_unwrapped(self):
        self.check(
            {"url": r"\href{https://example.com/paper}{the paper}",
             "doi": ""},
            "https://example.com/paper")

    def test_braced_url_unwrapped(self):
        self.check(
            {"url": "{https://example.com/paper}", "doi": ""},
            "https://example.com/paper")

    def test_braced_doi_unwrapped(self):
        self.check(
            {"url": "", "doi": "{10.1000/xyz}"},
            "https://doi.org/10.1000/xyz")

    def test_plain_url_with_braces_in_path_unchanged(self):
        self.check(
            {"url": "https://example.com/{a}", "doi": ""},
            "https://example.com/{a}")


if __name__ == "__main__":
    unittest.main()
