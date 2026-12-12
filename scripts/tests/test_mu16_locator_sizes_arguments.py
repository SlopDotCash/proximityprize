"""Argument validation for the mu16 locator-sizes census.

An order below 3 (``97 -16``, ``97 2``) selected no block sizes and
printed ``{'p': 97, 'mu_order': -16, 'rows': []}`` with exit 0; a
composite modulus (``25 4``) ran the census over a non-field, where
the Fermat "inverse" is not an inverse, and reported collinear
triples; a third argument was silently ignored; and a non-dividing
order or non-numeric argument died with a traceback.
"""

import ast
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_mu16_locator_sizes.py"


class Mu16LocatorSizesArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=180,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("rows", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused(self):
        for args in [("97", "-16"), ("97", "2"), ("97", "0"),
                     ("25", "4"), ("318665857834031151167461", "3"), ("97", "5"), ("x", "16"),
                     ("97", "16", "--bogus")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_smallest_nonempty_census(self):
        result = subprocess.run(
            [sys.executable, str(PROBE), "7", "3"],
            capture_output=True, text=True, timeout=30, check=True,
        )
        rows = ast.literal_eval(result.stdout)["rows"]
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["unordered_disjoint_triples_tested"], 1)
        self.assertEqual(rows[0]["collinear_triples"], 1)


if __name__ == "__main__":
    unittest.main()
