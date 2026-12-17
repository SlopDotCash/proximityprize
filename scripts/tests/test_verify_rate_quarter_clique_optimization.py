"""The five-clique certificate checks must not vanish under -O/-OO.

Every check in verify_rate_quarter_clique.py is an assert, so an optimized
run stripped them all and still printed the success verdict, including
``not_all_five_collinear: true``, without verifying anything.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "docs/kb/audits/verify_rate_quarter_clique.py"


class VerifyRateQuarterCliqueOptimization(unittest.TestCase):
    def test_optimized_runs_refused(self):
        for flag in ("-O", "-OO"):
            with self.subTest(flag=flag):
                result = subprocess.run(
                    [sys.executable, flag, str(PROBE)],
                    capture_output=True, text=True, timeout=300,
                    cwd=PROBE.parent)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn("not_all_five_collinear", result.stdout)
                self.assertIn("assertions disabled", result.stderr)

    def test_help_still_works_under_optimization(self):
        result = subprocess.run(
            [sys.executable, "-O", str(PROBE), "--help"],
            capture_output=True, text=True, timeout=300, cwd=PROBE.parent)
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
