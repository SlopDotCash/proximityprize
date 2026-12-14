"""CamelCase docstring words feed dedup similarity like spaced ones."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates as dedup

CAMEL = "errorCorrecting listDecoding wellKnown rounds processing"
SPACED = "error correcting list decoding well known rounds processing"


class CamelDocWordsTests(unittest.TestCase):
    def test_camel_and_spaced_spellings_share_words(self):
        self.assertEqual(dedup._doc_words(CAMEL), dedup._doc_words(SPACED))

    def test_acronym_boundary_splits(self):
        self.assertEqual(
            dedup._doc_words("parseJSONData HTTPResponse handling"),
            {"parse", "json", "data", "http", "response", "handling"})

    def test_unrelated_words_unchanged(self):
        self.assertEqual(
            dedup._doc_words("Prover function for processing rounds"),
            {"prover", "function", "processing", "rounds"})


if __name__ == "__main__":
    unittest.main()
