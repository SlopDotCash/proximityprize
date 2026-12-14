"""Argument validation for the G139 Phi-collision witness extractor.

r == s extracted a trivial self-collision witness (u = 1, every
identity holds) as if it were a collision, and bogus n/p/r/s values
tracebacked from the certificate checks.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/extract_g139_phi_collision_witnesses.py"
BASE = ("--n", "64", "--p", "17318209")


class ExtractG139Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, "-S", str(PROBE), *args],
                                capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_before_extracting(self):
        for args in [(*BASE, "--r", "3", "--s", "3"),
                     ("--n", "8", "--p", "73", "--r", "1", "--s", "2"),
                     ("--n", "8", "--p", "81", "--r", "1", "--s", "2"),
                     ("--n", "0", "--p", "97", "--r", "1", "--s", "2"),
                     ("--n", "63", "--p", "17318209", "--r", "1", "--s", "2"),
                     (*BASE, "--r", "0", "--s", "2"),
                     (*BASE, "--r", "1", "--s", "33"),
                     ("--n", "64", "--p", "97", "--r", "1", "--s", "2"),
                     (*BASE, "--r", "1", "--s", "2", "--label", "")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_modulus_above_mr_limit_refused_as_unverified_prime(self):
        # 3317044064679887385961985 = 5 * 663408812935977477192397 is
        # composite, exceeds DETERMINISTIC_MR_LIMIT
        # (3317044064679887385961981), and satisfies 4 | p - 1, so it
        # used to skip the primality gate entirely (is_prime raises
        # at/above the limit) and fail later, if at all, on unrelated
        # certificate checks instead of being refused as unverified.
        result = subprocess.run(
            [sys.executable, "-S", str(PROBE),
             "--n", "4", "--p", "3317044064679887385961985",
             "--r", "1", "--s", "2"],
            capture_output=True, text=True, timeout=30)
        self.assertNotEqual(result.returncode, 0)
        self.assertEqual(result.stdout, "")
        self.assertIn("prime modulus", result.stderr)
        self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
