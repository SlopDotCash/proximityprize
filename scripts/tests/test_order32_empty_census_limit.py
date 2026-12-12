"""Empty-census LIMIT validation for the order-32 spectrum probe.

The census ranges over primes p = 1 (mod 32) in [33, LIMIT], and the
first such prime is 97, not 33.  LIMIT values 33..96 therefore ran an
empty census (0 primes) yet still printed the spot checks and PASS,
and a non-numeric LIMIT died with an int() traceback.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_order32_weight13_spectrum.py"


class Order32EmptyCensusLimit(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("PASS", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_empty_census_limits_refused(self):
        for limit in ("33", "65", "96", "bogus"):
            with self.subTest(limit=limit):
                self.assert_refused(limit)


if __name__ == "__main__":
    unittest.main()
