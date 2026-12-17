"""Underscore-joined docstring words feed dedup similarity like spaced ones."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates as dedup

JOINED = "error_correcting list_decoding well_known rounds processing"
SPACED = "error correcting list decoding well known rounds processing"


class UnderscoreDocWordsTests(unittest.TestCase):
    def test_underscore_and_spaced_spellings_share_words(self):
        self.assertEqual(dedup._doc_words(JOINED), dedup._doc_words(SPACED))

    def test_near_duplicate_pair_is_reported(self):
        def decl(name, doc):
            return {"short_name": name, "name": name, "kind": "theorem",
                    "namespace": "", "line": 1, "doc": doc}
        data = {"files": {
            "ArkLib/A.lean": {"declarations": [decl("alpha", JOINED)]},
            "ArkLib/B.lean": {"declarations": [decl("beta", SPACED)]},
        }}
        report = "\n".join(dedup.render_doc_similarity_report(data, 0.85))
        self.assertIn("alpha", report)
        self.assertIn("beta", report)

    def test_unrelated_words_unchanged(self):
        self.assertEqual(
            dedup._doc_words("Prover function for processing rounds"),
            {"prover", "function", "processing", "rounds"})


if __name__ == "__main__":
    unittest.main()
