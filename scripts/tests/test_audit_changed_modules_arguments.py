"""Argument validation for audit-changed-modules.py.

argparse accepts any unambiguous long-option prefix by default, so
truncated spellings such as --jo or --ax were silently taken as
--jobs/--axioms and the audit ran with options the caller did not
spell out.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/audit-changed-modules.py"


class AuditChangedModulesArguments(unittest.TestCase):
    def test_abbreviated_long_options_refused(self):
        for args in [("HEAD", "--jo", "2"), ("HEAD", "--ax"),
                     ("HEAD", "--ti", "60"), ("HEAD", "--la", ".lake")]:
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
