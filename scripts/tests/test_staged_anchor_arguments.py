"""Argument validation for the staged-anchor digest check.

The probe takes one optional repo-root.  A second argument was
silently ignored (``. extra-typo`` printed PASS and exited 0), and a
nonexistent root died with a FileNotFoundError traceback.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = (ROOT / "scripts/probes"
         / "probe_t3_ceiling_column_non2power_staged_anchor.py")


class StagedAnchorArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("PASS", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [(".", "extra-typo"), ("/nonexistent-xyz",),
                     ("README.md",)]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
