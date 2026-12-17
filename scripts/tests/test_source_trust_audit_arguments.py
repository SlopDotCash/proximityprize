"""Argument validation for source-trust-audit.py.

argparse accepts any unambiguous long-option prefix by default, so
truncated spellings such as --base-r or --js were silently taken as
--base-ref/--json and the audit ran (writing the inventory to the
--json path) with options the caller did not spell out.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/source-trust-audit.py"


class SourceTrustAuditArguments(unittest.TestCase):
    def test_abbreviated_long_options_refused(self):
        for args in [("--base-r", "HEAD"), ("--js", "inventory.json"),
                     ("--b", "HEAD"), ("--j", "inventory.json")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(SCRIPT), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertIn("unrecognized arguments", result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
