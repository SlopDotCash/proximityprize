"""Argument validation for the mu256 joint-transfer probe.

A negative or unit --block was passed to the BKZ reduction (only
after field verification, compilation, and the ratio lattice), a
duplicate --shifts entry repeated an expensive shift check, and the
flint import at module top blocked argument handling where flint is
absent.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu256_joint_transfer.py"


class Mu256JointTransferArguments(unittest.TestCase):
    def test_bad_block_or_repeated_shift_refused_before_flint(self):
        for args in [("--block", "-1"), ("--block", "1"),
                     ("--shifts", "1", "1"),
                     ("--block", "-2", "--shifts", "3")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, "-S", str(PROBE), *args],
                    capture_output=True, text=True, timeout=30)
                self.assertNotEqual(result.returncode, 0, result.stderr)
                self.assertEqual(result.stdout, "")
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
