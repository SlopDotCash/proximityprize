"""Near-duplicate docstrings match across Unicode normalization forms.

A docstring saved decomposed (NFD, as macOS editors produce) tokenized
into fragments -- ``cafe`` and ``sume`` from ``résumé`` -- so its
Jaccard similarity with the composed (NFC) copy of the same text fell
below threshold and the duplicate pair was never reported. Case
folding matters the same way: ``straße`` and ``STRASSE`` are the same
word, but ``lower()`` keeps them apart.
"""

import sys
import unicodedata
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from find_dedup_candidates import render_doc_similarity_report

DOC = "café résumé naïve façade alpha bravo charlie"


def declaration(name, doc):
    return {
        "short_name": name.rsplit(".", 1)[1],
        "name": name,
        "kind": "theorem",
        "namespace": "Ns",
        "line": 1,
        "doc": doc,
    }


def report(doc_a, doc_b):
    data = {"files": {
        "A.lean": {"declarations": [declaration("Ns.alpha", doc_a)]},
        "B.lean": {"declarations": [declaration("Ns.beta", doc_b)]},
    }}
    return render_doc_similarity_report(data, 0.85)[0]


class DocNormalizationTests(unittest.TestCase):
    def test_decomposed_docstring_matches_composed_copy(self):
        decomposed = unicodedata.normalize("NFD", DOC)
        self.assertNotEqual(decomposed, DOC)
        self.assertIn("1 cross-file pairs", report(DOC, decomposed))

    def test_case_folded_docstring_matches(self):
        self.assertIn("1 cross-file pairs", report(
            "straße alpha bravo charlie delta echo",
            "STRASSE alpha bravo charlie delta echo"))

    def test_unrelated_docstrings_stay_unpaired(self):
        self.assertIn("0 cross-file pairs", report(
            DOC, "zebra yodel xray whiskey victor uniform tango"))


if __name__ == "__main__":
    unittest.main()
