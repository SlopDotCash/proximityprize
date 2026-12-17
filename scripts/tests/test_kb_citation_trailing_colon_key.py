#!/usr/bin/env python3
"""A BibTeX key ending in ':' or '.' still counts as cited.

The scaffold's safe-key pattern allows keys like ``a:``, but the
citation extractor stripped trailing ':'/'.' from the bracket token
before matching, so ``[a:]`` matched no key at all -- or the different
key ``a`` when both existed. An exact (or case-folded) match on the
raw token must win; the stripped spelling is only the locator
fallback (``[Smith2020: Thm 1.1]``).
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
from extract_lean_citations import extract_bracket_keys


class TrailingColonKeyCitationTests(unittest.TestCase):
    def test_key_ending_in_colon_counted(self):
        self.assertEqual(
            extract_bracket_keys("[a:]", {"a:"}), {"a:"})
        self.assertEqual(
            extract_bracket_keys("[A:]", {"a:"}), {"a:"})

    def test_exact_key_wins_over_stripped_key(self):
        self.assertEqual(
            extract_bracket_keys("[a:]", {"a:", "a"}), {"a:"})
        self.assertEqual(
            extract_bracket_keys("[Smith2020.]", {"Smith2020.", "Smith2020"}),
            {"Smith2020."})

    def test_slash_pairs_keep_exact_and_locator_spellings(self):
        keys = {"Smith", "Jones"}
        for citation in ("[Smith/Jones: Thm 1]", "[Smith/Jones.]"):
            with self.subTest(citation=citation):
                self.assertEqual(extract_bracket_keys(citation, keys), keys)
        self.assertEqual(extract_bracket_keys("[Smith/Jones.]", keys | {"Jones."}),
                         {"Smith", "Jones."})
        self.assertEqual(extract_bracket_keys("[Smith/Jones.]", keys | {"Smith/Jones"}),
                         {"Smith/Jones"})

    def test_locator_spellings_unchanged(self):
        keys = {"Smith2020", "Jones2021"}
        self.assertEqual(
            extract_bracket_keys("[Smith2020: Thm 1.1]", keys), {"Smith2020"})
        self.assertEqual(
            extract_bracket_keys("[Smith2020.]", keys), {"Smith2020"})
        self.assertEqual(
            extract_bracket_keys("[Smith2020 and Jones2021]", keys),
            {"Smith2020", "Jones2021"})


if __name__ == "__main__":
    unittest.main()
