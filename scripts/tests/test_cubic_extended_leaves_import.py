"""The extended_leaves probe must import and run from a fresh checkout.

maxdim=0 forces every leaf into the extended exhaustive-search branch,
so the lattice6 PR / nullspace_mod / matmul_mod helpers are exercised,
not just the import.

It imported twofull_lattice5, which is not in the repository (the
in-tree successors are twofull_lattice6/7, with the same PR /
nullspace_mod / matmul_mod helpers it uses), so it died immediately
with ModuleNotFoundError.
"""

import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/cubic_benefit_char0/extended_leaves.py"


class CubicExtendedLeavesImport(unittest.TestCase):
    def test_small_run_from_unrelated_working_directory(self):
        with tempfile.TemporaryDirectory() as directory:
            result = subprocess.run(
                [sys.executable, str(PROBE), "8", "3", "0"],
                capture_output=True, text=True, timeout=300, cwd=directory,
            )
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        self.assertIn("5 extended leaves", result.stdout)
        self.assertIn("configurations", result.stdout)


if __name__ == "__main__":
    unittest.main()
