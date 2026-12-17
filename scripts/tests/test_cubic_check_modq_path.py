"""The check_modq probe must run from a fresh checkout, any working directory.

Before the fix it died immediately: FileNotFoundError: 'sel544.json' unless the working directory happened to be the script's own directory.
The regression test runs it from an unrelated temporary directory and
checks its verdict output.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/check_modq.py"


class CubicCheckModqPath(unittest.TestCase):
    def test_runs_from_unrelated_working_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(PROBE)],
                capture_output=True, text=True, timeout=300, cwd=directory,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('solvable exactly at those primes: True', result.stdout)


if __name__ == "__main__":
    unittest.main()
