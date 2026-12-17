"""Argument validation for the tiered order-3 profile search.

An unknown MODE silently ran the tiered bound under the bogus
label, an unsupported rate or budget tracebacked with KeyError,
extra arguments were dropped, and an empty m/W window reported
"0 feasible" for a search that never ran.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/order3_tiered_search.py"


class Order3TieredSearchArguments(unittest.TestCase):
    def run_probe(self, *args, cwd=None):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=cwd or ROOT,
        )

    def assert_refused(self, *args, cwd=None):
        result = self.run_probe(*args, cwd=cwd)
        self.assertNotEqual(result.returncode, 0, result.stdout)
        self.assertNotIn("Traceback", result.stderr)
        return result

    def test_invalid_arguments_refused(self):
        for args in [("2", "bls", "bogus", "10", "10", "5", "5"),
                     ("3", "bls", "tiered", "10", "10", "5", "5"),
                     ("2", "bogus", "tiered", "10", "10", "5", "5"),
                     ("2", "bls", "tiered", "10", "5", "5", "5"),
                     ("2", "bls", "tiered", "10", "10", "5", "5", "EXTRA")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("command:", result.stdout)

    def test_valid_search_still_runs(self):
        result = self.run_probe("2", "bls", "tiered", "10", "10", "5", "5")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("rate 1/2", result.stdout)



if __name__ == "__main__":
    unittest.main()
