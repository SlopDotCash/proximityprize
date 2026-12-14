import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates as dedup


def catalog(doc_a, doc_b):
    def entry(name, doc, line):
        return {"name": name, "short_name": name, "doc": doc, "line": line}
    return {"files": {
        "ArkLib/A.lean": {"declarations": [entry("alpha", doc_a, 1)]},
        "ArkLib/B.lean": {"declarations": [entry("beta", doc_b, 1)]},
    }, "stats": {}}


class HyphenatedDocWords(unittest.TestCase):
    def test_hyphenated_and_spaced_spellings_match(self):
        hyphenated = ("well-known error-correcting list-decoding "
                      "proximity-testing soundness-bound")
        spaced = ("well known error correcting list decoding "
                  "proximity testing soundness bound")
        self.assertEqual(dedup._doc_words(hyphenated),
                         dedup._doc_words(spaced))

    def test_near_duplicate_pair_is_reported(self):
        data = catalog(
            "well-known error-correcting list-decoding proximity-testing",
            "well known error correcting list decoding proximity testing")
        report = "\n".join(dedup.render_doc_similarity_report(data, 0.5))
        self.assertIn("1 cross-file pairs", report)

    def test_unrelated_docstrings_stay_unpaired(self):
        data = catalog(
            "well-known error-correcting list-decoding proximity-testing",
            "banana hammock telescope umbrella waterfall xylophone")
        report = "\n".join(dedup.render_doc_similarity_report(data, 0.5))
        self.assertIn("0 cross-file pairs", report)


if __name__ == "__main__":
    unittest.main()
