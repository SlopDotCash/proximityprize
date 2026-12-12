"""LIMIT validation for the order-32 weight-{1,3} spectrum census.

The census ranges over primes p = 1 (mod 32) in [33, LIMIT].  A LIMIT
below 33 (or a stray extra argument, silently ignored) made the census
empty while the probe still printed its spot checks and PASS, so an
empty census read as a successful one.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_order32_weight13_spectrum.py"


class Order32Weight13Arguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("PASS", result.stdout, f"args={args}")

    def test_empty_census_limit_refused(self):
        for limit in ("0", "-100", "32"):
            with self.subTest(limit=limit):
                self.assert_refused(limit)

    def test_extra_argument_refused(self):
        self.assert_refused("33", "extra")


if __name__ == "__main__":
    unittest.main()
