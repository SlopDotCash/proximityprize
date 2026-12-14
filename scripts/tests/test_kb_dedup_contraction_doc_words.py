"""Contracted docstring words feed dedup similarity like expanded ones."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates as dedup

CONTRACTED = "doesn't shouldn't wouldn't couldn't haven't won't cannot rounds"
EXPANDED = "does not should not would not could not have not will not can not rounds"


class ContractionDocWordsTests(unittest.TestCase):
    def test_contracted_and_expanded_spellings_share_words(self):
        self.assertEqual(dedup._doc_words(CONTRACTED), dedup._doc_words(EXPANDED))

    def test_curly_apostrophe_contraction_folds(self):
        self.assertEqual(
            dedup._doc_words("doesn’t process rounds"),
            {"does", "process", "rounds"})

    def test_unrelated_words_unchanged(self):
        self.assertEqual(
            dedup._doc_words("Prover function for processing rounds"),
            {"prover", "function", "processing", "rounds"})


if __name__ == "__main__":
    unittest.main()
