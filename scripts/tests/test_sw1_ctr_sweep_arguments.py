"""Empty-sweep validation for the SW1 CTR structured-families probe.

A reversed octave range (--pmin 20 --pmax 10) or --per 0 selected no
primes at all, yet the sweep printed an empty table and "PASS" with
exit 0, so a sweep that examined nothing read as a passing sweep.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/sw1_ctr_structured_families.py"


class Sw1CtrSweepArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), "sweep", *args],
            capture_output=True, text=True, timeout=60,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("PASS", result.stdout + result.stderr, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_empty_sweep_refused(self):
        for args in [("--pmin", "20", "--pmax", "10"),
                     ("--pmin", "10", "--pmax", "12", "--per", "0"),
                     ("--pmin", "10", "--pmax", "12", "--per", "-1"),
                     ("--pmin", "-5", "--pmax", "-1"),
                     ("--pmin", "0", "--pmax", "0"),
                     ("--n", "0", "--pmin", "10", "--pmax", "12")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_one_prime_sweep_runs(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "sweep", "--n", "8", "--k", "2", "--a", "4",
             "--pmin", "4", "--pmax", "4", "--per", "1", "--max-pairs", "1"],
            capture_output=True, text=True, timeout=60,
        )
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("[17]", result.stdout)
        self.assertIn("[SWEEP TABLE]", result.stdout)
        self.assertIn("PASS", result.stdout)


if __name__ == "__main__":
    unittest.main()
