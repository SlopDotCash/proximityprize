#!/usr/bin/env python3
"""Identical docstrings must be reported however many declarations share them.

Doc-similarity candidates are bucketed by their longest words, and any
bucket with more than 40 declarations was skipped wholesale. That is
exactly the copy-paste cluster the report exists to surface: 41
declarations with byte-identical docstrings in different files reported
"0 cross-file pairs" instead of the 820 identical pairs.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import find_dedup_candidates as fd

DOC = "alpha beta gamma delta epsilon zeta eta theta iota kappa"


def decl(i):
    return {
        "short_name": f"name{i}",
        "name": f"N{i}.name{i}",
        "kind": "def",
        "namespace": f"N{i}",
        "line": 1,
        "doc": DOC,
    }


class LargeBucketTests(unittest.TestCase):
    def test_identical_docstrings_beyond_bucket_cap_are_reported(self):
        data = {"files": {f"F{i}.lean": {"declarations": [decl(i)]}
                          for i in range(41)}}
        lines = fd.render_doc_similarity_report(data, 0.85)
        self.assertIn("820 cross-file pairs", lines[0])


if __name__ == "__main__":
    unittest.main()
