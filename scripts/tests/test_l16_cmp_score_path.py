"""The cmp_score probe must run from a fresh checkout, any working directory.

Before the fix it died immediately: FileNotFoundError: 'mc_uniform_pool.py' unless the working directory happened to be the script's own directory (and its probe import pointed at a personal /tmp scratchpad directory).
The regression test runs it from an unrelated temporary directory and
checks its verdict output.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/l16/mine/cmp_score.py"


class L16CmpScorePath(unittest.TestCase):
    def test_runs_from_unrelated_working_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(PROBE)],
                capture_output=True, text=True, timeout=300, cwd=directory,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('score mismatches: 0', result.stdout)


if __name__ == "__main__":
    unittest.main()
