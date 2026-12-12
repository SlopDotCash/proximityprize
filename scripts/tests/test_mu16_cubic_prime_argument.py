"""P-argument handling for the mu16 cubic four-clique probe.

A bogus P died with a ValueError traceback at import time, before
the usage/prime validation in main() could run.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_mu16_cubic_four_clique.py"


class Mu16CubicPrimeArgument(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bogus_prime_refused_cleanly(self):
        for args in [("bogus",), ("97.5",), ("",), ("bogus", "extra")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
