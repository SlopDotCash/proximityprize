#!/usr/bin/env python3
"""A truncated --check must not silently turn the migration read-only.

argparse accepts unambiguous long-option abbreviations by default, so
``remap_downstream_imports.py --che`` ran as ``--check``: the operator
asked for the migration, got a candidate report instead, and no
downstream caller was rewritten.
"""
import sys
import unittest
from pathlib import Path
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "integration"))
import remap_downstream_imports as remap


class RemapAbbreviatedCheckFlagTests(unittest.TestCase):
    def test_abbreviated_check_is_refused(self):
        with patch.object(sys, "argv", ["remap_downstream_imports.py", "--che"]):
            with self.assertRaises(SystemExit) as caught:
                remap.main()
        self.assertEqual(caught.exception.code, 2)


if __name__ == "__main__":
    unittest.main()
