"""Refuse duplicate/abbreviated --require-ancestor in check_consolidation.py.

A repeated ``--require-ancestor`` was silently accepted and an
abbreviated spelling such as ``--require-anc`` was accepted as the
flag, so a truncated option quietly enabled the ancestor gate.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/integration/check_consolidation.py"


class CheckConsolidationDuplicateFlag(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args],
                              capture_output=True, text=True, timeout=120, cwd=ROOT)

    def test_duplicate_flag_refused(self):
        result = self.run_script("--require-ancestor", "--require-ancestor")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)

    def test_abbreviated_refused(self):
        result = self.run_script("--require-anc")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)

    def test_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--require-ancestor", result.stdout)


if __name__ == "__main__":
    unittest.main()
