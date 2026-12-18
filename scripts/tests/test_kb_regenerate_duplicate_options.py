"""regenerate must refuse a repeated --no-paper-stubs flag.

The flag was a plain ``store_true``, so spelling it twice was silently
accepted instead of failing as the usage error a duplicated option is.
"""
from pathlib import Path
import subprocess
import sys
import unittest

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/regenerate.py"


class DuplicateOptionsTests(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run(
            [sys.executable, str(SCRIPT), *args],
            capture_output=True, text=True, timeout=120, cwd=ROOT)

    def test_duplicate_flag_is_refused(self):
        result = self.run_script("--no-paper-stubs", "--no-paper-stubs")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)

    def test_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--no-paper-stubs", result.stdout)


if __name__ == "__main__":
    unittest.main()
