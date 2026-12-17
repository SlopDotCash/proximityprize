"""Import-path validation for the structured list profile verify one anchor probe.

The probe inserted the relative path 'intree_copy' into sys.path, but that
directory is not in the tree and the modules it imports
(probe_oriented_fiber_lists, probe_reciprocal_fiber_lists) live in
scripts/probes/, so the probe died with ModuleNotFoundError from any
working directory.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/structured_list_profile/verify_one_anchor.py"


class StructuredListProfileVerifyOneAnchorImports(unittest.TestCase):
    def test_runs_from_unrelated_cwd(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = subprocess.run(
                [sys.executable, str(PROBE)],
                capture_output=True, text=True, timeout=300, cwd=tmp,
            )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("predicted mode population", result.stdout)


if __name__ == "__main__":
    unittest.main()
