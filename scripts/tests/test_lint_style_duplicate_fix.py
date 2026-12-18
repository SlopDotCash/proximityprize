"""Refuse duplicate --fix and unknown options in lint-style.py.

A repeated ``--fix`` was silently collapsed, and an unknown option
such as ``--fi`` was treated as a filename, so a mistyped flag ran
the linter (in fix mode, rewriting files) instead of failing as a
usage error.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/lint-style.py"


class LintStyleDuplicateFix(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args],
                              capture_output=True, text=True, timeout=120, cwd=ROOT)

    def test_duplicate_fix_refused(self):
        result = self.run_script("--fix", "--fix", "ArkLib.lean")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("--fix may only be given once", result.stderr)

    def test_unknown_option_refused_not_treated_as_file(self):
        for flag in ("--fi", "--unknown"):
            with self.subTest(flag=flag):
                result = self.run_script(flag, "ArkLib.lean")
                self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
                self.assertIn("unrecognized argument", result.stderr)

    def test_no_files_still_usage_error(self):
        result = self.run_script("--fix")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("Usage: lint-style.py", result.stderr)


if __name__ == "__main__":
    unittest.main()
