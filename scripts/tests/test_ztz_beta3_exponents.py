"""Exponent-argument handling for the ztz beta3 ladder.

Duplicate exponents repeated the whole prime search/emission, and
a bogus exponent trace-backed.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_ztz_beta3_ladder.py"


class ZtzBeta3Exponents(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_duplicate_and_bogus_exponents_refused(self):
        for args in [("9", "9"), ("bogus",), ("9", "bogus")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
