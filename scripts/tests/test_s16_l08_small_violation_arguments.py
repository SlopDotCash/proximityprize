"""s16_l08_small_violation argument validation.

Out-of-domain bounds used to exit 0 having checked nothing: ``--nmax 1``
printed no rows, ``--nmax 3`` silently stopped at n=2, and ``--pmax 3``
printed "all depths r < None checked" with 0 violations.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/s16_l08_small_violation.py"


class S16L08SmallViolationArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [("--nmax", "1"), ("--nmax", "0"), ("--nmax", "3"),
                     ("--nmax", "-2"), ("--pmax", "3", "--nmax", "2"),
                     ("--pmax", "40", "--nmax", "32"),
                     ("--pmax", "2"), ("--pma", "4000")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_small_valid_run_reports_a_real_seal(self):
        result = self.run_probe("--pmax", "20", "--nmax", "4")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("# n=2:", result.stdout)
        self.assertIn("# n=4:", result.stdout)
        self.assertNotIn("r < None", result.stdout)

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
