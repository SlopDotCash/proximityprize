#!/usr/bin/env python3
"""Overlapping extract roots must not double-count files/declarations in stats."""
import sys
import tempfile
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import extract_declarations as ed


class OverlappingRootsTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        (self.root / "sub").mkdir()
        (self.root / "sub" / "A.lean").write_text("def foo : Nat := 1\n", encoding="utf-8")
        (self.root / "B.lean").write_text("def bar : Nat := 2\n", encoding="utf-8")

    def assert_totals_match_catalog(self, payload):
        self.assertEqual(len(payload["files"]), 2)
        self.assertEqual(sum(s["files"] for s in payload["stats"].values()), 2)
        self.assertEqual(
            sum(s["declarations"] for s in payload["stats"].values()), 2
        )

    def test_nested_root_does_not_double_count(self):
        payload = ed.extract_declarations([self.root, self.root / "sub"])
        self.assert_totals_match_catalog(payload)

    def test_same_root_twice_does_not_double_count_or_zero(self):
        payload = ed.extract_declarations([self.root, self.root])
        self.assert_totals_match_catalog(payload)


if __name__ == "__main__":
    unittest.main()
