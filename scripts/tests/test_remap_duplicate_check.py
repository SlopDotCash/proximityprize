"""Refuse duplicate/abbreviated --check in remap_downstream_imports.py.

A repeated ``--check`` was silently accepted and an abbreviated
spelling such as ``--che`` was accepted as ``--check``, so a truncated
flag quietly selected report-only mode.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/remap_downstream_imports.py"

class RemapDuplicateCheck(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args],
                              capture_output=True, text=True, timeout=120, cwd=ROOT)
    def test_duplicate_check_refused(self):
        result = self.run_script("--check", "--check")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)
    def test_abbreviated_refused(self):
        result = self.run_script("--che")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
    def test_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--check", result.stdout)

if __name__ == "__main__":
    unittest.main()
