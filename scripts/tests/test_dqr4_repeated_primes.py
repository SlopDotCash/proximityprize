"""Repeated-prime and falsifier validation for the DQR-4 probe.

``--primes 257 257 --max-n 2`` ran the same prime's level table twice
and exited 0, and ``--falsifier-m 3`` died with a ValueError traceback
from the falsifier instead of a clean refusal, even though the other
invalid domains in this probe are refused via ``parser.error``.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_dqr4_adjoining_twist_discrepancy.py"


class Dqr4RepeatedPrimes(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_repeated_prime_and_bad_falsifier_refused(self):
        for args in [("--primes", "257", "257", "--max-n", "2"),
                     ("--primes", "257", "--max-n", "2",
                      "--falsifier-m", "3"),
                     ("--primes", "257", "--max-n", "2",
                      "--falsifier-m", "2")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
