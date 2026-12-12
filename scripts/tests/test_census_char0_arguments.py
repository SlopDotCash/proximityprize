"""Argument validation for the characteristic-zero pencil census.

Extra arguments were dropped, and impossible parameters -- three
disjoint d-fibres that cannot fit in mu_N, or q not a prime
1 mod N -- printed an empty census and exited 0.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/transfer_wall_referee/census_char0.py"


class CensusChar0Arguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )

    def assert_refused(self, *args):
        result = self.run_probe(*args)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_invalid_arguments_refused(self):
        for args in [("6", "2", "13"), ("8", "3", "97"), ("8", "0"), ("8", "2", "91"),
                     ("8", "2", "101"), ("8", "2", "97", "EXTRA"), ("x", "2")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("triples", result.stdout)

    def test_valid_census_still_runs(self):
        result = self.run_probe("8", "2", "97")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("N=8 d=2 q=97", result.stdout)


if __name__ == "__main__":
    unittest.main()
