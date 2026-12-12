"""Regression tests: dedup --doc-threshold / --min-group domain validation.

A Jaccard threshold outside [0, 1] (or NaN, which ``float`` happily
parses) silently produced an empty near-duplicate section under a
true-looking heading, and a negative threshold reported pairs with no
similarity at all. A mistyped flag must fail loudly instead of writing a
report that reads as "no duplicates".
"""
import json
import math
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS / "kb"))

import find_dedup_candidates as dedup

DATA = {
    "files": {
        "a.lean": {"declarations": [{
            "short_name": "foo", "name": "A.foo", "kind": "theorem",
            "namespace": "A", "line": 1,
            "doc": "alpha bravo charlie delta echo",
        }]},
        "b.lean": {"declarations": [{
            "short_name": "foo", "name": "B.foo", "kind": "theorem",
            "namespace": "B", "line": 1,
            "doc": "alpha bravo charlie delta echo",
        }]},
    },
    "stats": {},
}


class DedupThresholdDomainTests(unittest.TestCase):
    def test_out_of_domain_thresholds_raise(self):
        for threshold in (1.5, -0.5, math.nan, math.inf):
            with self.assertRaises(ValueError, msg=str(threshold)):
                dedup.build_report(DATA, doc_threshold=threshold)

    def test_non_positive_min_group_raises(self):
        for min_group in (0, -3):
            with self.assertRaises(ValueError, msg=str(min_group)):
                dedup.build_report(DATA, min_group=min_group)

    def test_boundary_thresholds_still_work(self):
        self.assertIn("1 cross-file pairs",
                      dedup.build_report(DATA, doc_threshold=1.0))
        self.assertIn("1 cross-file pairs",
                      dedup.build_report(DATA, doc_threshold=0.0))

    def test_cli_rejects_bad_threshold_without_writing(self):
        with tempfile.TemporaryDirectory() as tmp:
            catalog = Path(tmp) / "decls.json"
            catalog.write_text(json.dumps(DATA), encoding="utf-8")
            output = Path(tmp) / "dedup.md"
            with mock.patch.object(
                sys, "argv",
                ["find_dedup_candidates.py", "--in", str(catalog),
                 "--out", str(output), "--doc-threshold", "nan"],
            ):
                with self.assertRaises(SystemExit):
                    dedup.main()
            self.assertFalse(output.exists())


if __name__ == "__main__":
    unittest.main()
