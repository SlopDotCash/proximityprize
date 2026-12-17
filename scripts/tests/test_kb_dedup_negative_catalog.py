#!/usr/bin/env python3
"""Negative catalog counts/lines are malformed, not report material.

``_validate_catalog`` checked field types but not ranges: a catalog
with ``{"files": -1, "declarations": -2}`` stats rendered a report
claiming negative totals, and a declaration at line 0 or -3 rendered
links to ``#L0``/``#L-3`` -- a truncated or hand-edited catalog
passing as a fresh report instead of the named malformed error.
"""
import sys
import unittest
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "kb"))
import find_dedup_candidates as dedup


def catalog(stats=None, line=1):
    return {
        "files": {"a.lean": {"declarations": [{
            "short_name": "foo", "name": "foo", "kind": "def",
            "namespace": "", "doc": "", "line": line,
        }]}},
        "stats": stats if stats is not None
        else {"ArkLib": {"files": 1, "declarations": 1}},
    }


class DedupNegativeCatalogTests(unittest.TestCase):
    def test_negative_stats_are_rejected(self):
        for stats in ({"ArkLib": {"files": -1, "declarations": 1}},
                      {"ArkLib": {"files": 1, "declarations": -2}}):
            with self.subTest(stats=stats):
                with self.assertRaises(ValueError):
                    dedup.build_report(catalog(stats=stats))

    def test_non_positive_line_is_rejected(self):
        for line in (0, -3):
            with self.subTest(line=line):
                with self.assertRaises(ValueError):
                    dedup.build_report(catalog(line=line))

    def test_well_formed_catalog_still_renders(self):
        self.assertIn("1 files, 1 declarations",
                      dedup.build_report(catalog()))


if __name__ == "__main__":
    unittest.main()
