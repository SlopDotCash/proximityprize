"""Argument validation for the capped/truncated order-3 search.

A budget exponent below 128 silently became a fractional budget,
an unsupported rate searched the wrong k, an empty window or a cap
window above every W/3 reported "0 feasible" for a search that
never ran, and extra arguments were dropped.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/order3_capped_trunc_search.py"


class Order3CappedTruncSearchArguments(unittest.TestCase):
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
        for args in [("2", "100", "10", "10", "5", "5", "0", "1", "5", "1"),
                     ("2", "bogus", "10", "10", "5", "5", "0", "1", "5", "1"),
                     ("3", "bls", "10", "10", "5", "5", "0", "1", "5", "1"),
                     ("2", "bls", "10", "5", "5", "5", "0", "1", "5", "1"),
                     ("2", "bls", "10", "10", "5", "5", "2", "3", "5", "1"),
                     ("2", "bls", "10", "10", "5", "5", "0", "1", "5", "0"),
                     ("2", "bls", "10", "10", "5", "5", "0", "1", "5", "1", "EXTRA")]:
            with self.subTest(args=args):
                result = self.assert_refused(*args)
                self.assertNotIn("command:", result.stdout)

    def test_valid_search_still_runs(self):
        result = self.run_probe("2", "bls", "10", "10", "5", "5", "0", "1", "5", "1")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("feasible (m,W,c) triples", result.stdout)



if __name__ == "__main__":
    unittest.main()
