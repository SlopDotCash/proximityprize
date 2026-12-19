#!/usr/bin/env python3
"""A truncated --no-paper-stubs must not silently skip paper scaffolding.

argparse accepts unambiguous long-option abbreviations by default, so
``regenerate.py --no`` ran as ``--no-paper-stubs``: a mistyped or
truncated flag quietly dropped the missing cited paper pages the run
was supposed to scaffold, while reporting a successful regeneration.
"""
import sys
import unittest
from pathlib import Path
from unittest import mock

SCRIPTS_DIR = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(SCRIPTS_DIR / "kb"))
import regenerate


class RegenerateAbbreviatedFlagTests(unittest.TestCase):
    def test_abbreviated_no_paper_stubs_is_refused(self):
        with mock.patch.object(sys, "argv", ["regenerate.py", "--no"]):
            with self.assertRaises(SystemExit) as caught:
                regenerate.parse_args()
        self.assertEqual(caught.exception.code, 2)

    def test_full_no_paper_stubs_still_parses(self):
        with mock.patch.object(
                sys, "argv", ["regenerate.py", "--no-paper-stubs"]):
            self.assertTrue(regenerate.parse_args().no_paper_stubs)


if __name__ == "__main__":
    unittest.main()
