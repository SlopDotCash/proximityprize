#!/usr/bin/env python3
"""Only a trailing BibTeX `and others` is the et-al marker.

Filtering every author spelled "others" also deleted a non-trailing
one (and a sole one) from the exported author list, although only the
trailing marker is et al.; a braced non-trailing `{others}` already
stayed, so the unbraced spelling was treated inconsistently.
"""
import sys
import unittest
from pathlib import Path

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import common


class AuthorsOthersPositionTests(unittest.TestCase):
    def test_trailing_others_is_still_dropped(self):
        self.assertEqual(
            common.split_authors("Smith, John and Doe, Jane and others"),
            ["Smith, John", "Doe, Jane"])
        self.assertEqual(
            common.split_authors("Smith, John and {others}"),
            ["Smith, John"])

    def test_non_trailing_others_stays(self):
        self.assertEqual(
            common.split_authors("Smith, John and others and Doe, Jane"),
            ["Smith, John", "others", "Doe, Jane"])
        self.assertEqual(
            common.split_authors("others and Doe, Jane"),
            ["others", "Doe, Jane"])
        self.assertEqual(common.split_authors("others"), ["others"])


if __name__ == "__main__":
    unittest.main()
