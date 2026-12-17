"""The check_source probe must run from a fresh checkout, any working directory.

Before the fix it died immediately: ModuleNotFoundError: No module named 'probe_half_list_uniform_length' (its sys.path entry was a personal /tmp scratchpad directory).
The regression test runs it from an unrelated temporary directory and
checks its verdict output.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/audits_2026_11_28/list_half/check_source.py"


class ListHalfCheckSourcePath(unittest.TestCase):
    def test_runs_from_unrelated_working_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(PROBE)],
                capture_output=True, text=True, timeout=300, cwd=directory,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn('source mismatches: 0', result.stdout)
        self.assertIn('slots mismatches: 0', result.stdout)


if __name__ == "__main__":
    unittest.main()
