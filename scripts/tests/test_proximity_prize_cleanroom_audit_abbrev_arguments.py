#!/usr/bin/env python3
"""proximity_prize_cleanroom_audit must refuse abbreviated options."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/proximity_prize_cleanroom_audit.py"


class CleanroomAuditAbbrevArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)

    def test_abbreviated_manifest_refused(self):
        result = self.run_probe("--mani", "x", "--dry-run")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("unrecognized arguments: --mani", result.stderr)

    def test_exact_help_still_runs(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("--manifest", result.stdout)


if __name__ == "__main__":
    unittest.main()
