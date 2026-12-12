"""Regression tests: non-ASCII docstring words feed dedup similarity."""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates as dedup

GREEK = "αλφα βήτα γάμμα δέλτα έψιλον ζήτα ήτα θήτα"


class UnicodeDocWordsTests(unittest.TestCase):
    def test_greek_and_accented_words_are_kept(self):
        words = dedup._doc_words(GREEK + " café résumé")
        self.assertIn("αλφα", words)
        self.assertIn("γάμμα", words)
        self.assertIn("café", words)
        self.assertIn("résumé", words)

    def test_identical_greek_docstrings_are_reported(self):
        def decl(name):
            return {"short_name": name, "name": name, "kind": "theorem",
                    "namespace": "", "line": 1, "doc": GREEK}
        data = {"files": {
            "ArkLib/A.lean": {"declarations": [decl("alpha")]},
            "ArkLib/B.lean": {"declarations": [decl("beta")]},
        }}
        report = "\n".join(dedup.render_doc_similarity_report(data, 0.85))
        self.assertIn("alpha", report)
        self.assertIn("beta", report)

    def test_ascii_words_unchanged(self):
        self.assertEqual(
            dedup._doc_words("Prover function for processing rounds"),
            {"prover", "function", "processing", "rounds"},
        )


if __name__ == "__main__":
    unittest.main()
