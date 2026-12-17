"""Regression tests: remap_downstream_imports refuses abbreviated flags."""
import subprocess
import sys
import unittest
from pathlib import Path

SCRIPT = (Path(__file__).resolve().parents[1]
          / "integration" / "remap_downstream_imports.py")


class RemapAbbreviatedArgumentsTests(unittest.TestCase):
    def test_abbreviated_check_is_refused(self):
        # argparse otherwise accepts any unambiguous prefix, so --che
        # silently ran the read-only check instead of refusing the
        # mistyped command line.
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "--che"],
            capture_output=True, text=True, timeout=30)
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("unrecognized arguments", result.stderr)


if __name__ == "__main__":
    unittest.main()
