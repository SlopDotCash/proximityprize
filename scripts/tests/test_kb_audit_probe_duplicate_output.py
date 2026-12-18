"""Refuse duplicate --output in scripts/kb/audit_probe_retention.py.

Plain argparse ``store`` is last-wins, so a repeated ``--output``
silently re-aimed the inventory write at the second path and dropped
the first instead of refusing the ambiguous command line.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = ROOT / "scripts/kb/audit_probe_retention.py"

class AuditProbeDuplicateOutput(unittest.TestCase):
    def run_script(self, *args):
        return subprocess.run([sys.executable, str(SCRIPT), *args],
                              capture_output=True, text=True, timeout=120, cwd=ROOT)
    def test_duplicate_output_refused(self):
        result = self.run_script("--output", "a.json", "--output", "b.json")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)
    def test_help_still_works(self):
        result = self.run_script("--help")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("--output", result.stdout)

if __name__ == "__main__":
    unittest.main()
