"""Bracket citations match BibTeX keys case-insensitively.

BibTeX itself matches citation keys case-insensitively (the bib loader
already rejects keys differing only by case as duplicates), so a Lean
comment citing ``[smith2020]`` cites the ``Smith2020`` entry; the
citation map missed it and lint reported the key as uncited.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import extract_lean_citations as elc


class CitationKeyCaseTests(unittest.TestCase):
    def test_case_variant_citation_counts_under_canonical_key(self):
        self.assertEqual(
            elc.extract_bracket_keys("[smith2020] and [SMITH2020, Thm 1]",
                                     {"Smith2020"}),
            {"Smith2020"})

    def test_unknown_key_still_ignored(self):
        self.assertEqual(
            elc.extract_bracket_keys("[Jones2021]", {"Smith2020"}), set())


if __name__ == "__main__":
    unittest.main()
