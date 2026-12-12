"""Prime validation for the quarter-32 symmetries screen.

The screen needs a prime p == 1 (mod 32) (an order-32 root in F_p).
A prime outside that congruence (17) died on a bare assert, a
composite (65) on StopIteration from the generator search, and
``65537 17`` ran the full 65537 screen before failing on 17.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_quarter_32_symmetries.py"


class Quarter32PrimeArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=300,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("survivors", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_primes_refused(self):
        for args in [("17",), ("65",), ("17", "17"), ("65537", "17")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
