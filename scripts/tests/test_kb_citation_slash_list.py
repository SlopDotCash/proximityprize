#!/usr/bin/env python3
"""Slash-separated citation lists must count both keys.

Committed Lean sources cite pairs as ``[GW13/KSY14]`` (and
``[AHIV17/BKS18]``), but the segment splitter only knew comma,
semicolon, ``and`` and ``&``: the whole ``GW13/KSY14`` token matched
no key, so the file was absent from the citation map entirely.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_lean_citations as citations


class CitationSlashListTests(unittest.TestCase):
    KEYS = {"GW13", "KSY14", "Smith2020"}

    def test_slash_pair_counts_both_keys(self):
        self.assertEqual(
            citations.extract_bracket_keys("[GW13/KSY14]", self.KEYS),
            {"GW13", "KSY14"})

    def test_slash_pair_with_locator_and_third_key(self):
        self.assertEqual(
            citations.extract_bracket_keys(
                "[GW13/KSY14, Smith2020 Thm 1.1]", self.KEYS),
            {"GW13", "KSY14", "Smith2020"})

    def test_key_containing_slash_still_matches_exactly(self):
        self.assertEqual(
            citations.extract_bracket_keys(
                "[10.1000/xyz]", {"10.1000/xyz"}),
            {"10.1000/xyz"})

    def test_bracketed_path_is_not_a_citation(self):
        # A path component folding to a key (CodingTheory/codingtheory)
        # must not turn a bracketed file path into a citation.
        self.assertEqual(
            citations.extract_bracket_keys(
                "[`ArkLib/Data/CodingTheory/Erasure.lean`]",
                {"codingtheory"}),
            set())
        self.assertEqual(
            citations.extract_bracket_keys(
                "[Data/CodingTheory]", {"codingtheory"}),
            set())

    def test_unknown_slash_words_still_match_nothing(self):
        self.assertEqual(
            citations.extract_bracket_keys("[Alien/cross]", self.KEYS),
            set())


if __name__ == "__main__":
    unittest.main()
