"""Regression tests for KB dedup docstring-similarity pairing."""

import sys
import unittest
from pathlib import Path

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

from find_dedup_candidates import render_doc_similarity_report

DOC = "alpha bravo charlie delta echo foxtrot golf hotel"


def declaration(name, line):
    return {
        "short_name": name.rsplit(".", 1)[1],
        "name": name,
        "kind": "theorem",
        "namespace": "Ns",
        "line": line,
        "doc": DOC,
    }


class DedupPairTests(unittest.TestCase):
    def test_same_names_in_different_files_are_distinct_pairs(self):
        data = {
            "files": {
                "A.lean": {"declarations": [declaration("Ns.alpha", 1)]},
                "B.lean": {"declarations": [declaration("Ns.beta", 1)]},
                "C.lean": {"declarations": [declaration("Ns.alpha", 1)]},
                "D.lean": {"declarations": [declaration("Ns.beta", 1)]},
            }
        }
        lines = render_doc_similarity_report(data, 0.85)
        # Every cross-file pair is reported: the four alpha/beta pairings
        # plus the two same-name pairs (A/C alpha, B/D beta), which the
        # integrated dedup report also compares.
        self.assertIn("(Jaccard ≥ 0.85, 6 cross-file pairs)", lines[0])
        text = "\n".join(lines)
        for left, right in [("A", "B"), ("A", "D"), ("B", "C"), ("C", "D")]:
            with self.subTest(pair=(left, right)):
                self.assertIn(f"[{left}.lean:1]", text)
                self.assertRegex(
                    text,
                    rf"\[{left}\.lean:1\]\([^)]*\) vs `Ns\.\w+` \[{right}\.lean:1\]",
                )


if __name__ == "__main__":
    unittest.main()
