"""Argument handling for the five-coset moments verifier.

Bogus n/p trace-backed, n=0 divided by zero, and a p not congruent
to 1 mod n died on a bare assert.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_five_coset_moments.py"


class FiveCosetArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_bad_arguments_refused_cleanly(self):
        for args in [("bogus", "97"), ("16", "bogus"), ("0", "97"),
                     ("-16", "97"), ("16", "1"), ("16", "98")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
