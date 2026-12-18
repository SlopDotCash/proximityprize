#!/usr/bin/env python3
"""source-trust-audit must refuse duplicate scalar options."""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/source-trust-audit.py"


class SourceTrustAuditDuplicateOptions(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60, cwd=ROOT)

    def test_duplicate_base_ref_refused(self):
        result = self.run_probe("--base-ref", "a", "--base-ref", "b")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)

    def test_duplicate_json_refused_before_writing(self):
        result = self.run_probe("--json", "a.json", "--json=b.json")
        self.assertEqual(result.returncode, 2, result.stdout + result.stderr)
        self.assertIn("may only be given once", result.stderr)
        self.assertFalse((ROOT / "a.json").exists())
        self.assertFalse((ROOT / "b.json").exists())

    def test_exact_help_still_runs(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("--base-ref", result.stdout)


if __name__ == "__main__":
    unittest.main()
