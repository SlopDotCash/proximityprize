"""carbon bgk m4 probe must run from any working directory.

It opened its companion note via a repository-root-relative path, so
running it from outside the checkout root died with FileNotFoundError.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_carbon_bgk_m4_stepanov_moments.py"


class CarbonBgkM4Path(unittest.TestCase):
    def test_runs_from_unrelated_working_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(PROBE)],
                capture_output=True, text=True, timeout=300, cwd=directory,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("[OK] M4 verified", result.stdout)


if __name__ == "__main__":
    unittest.main()
