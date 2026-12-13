"""Argument validation for the capped order-3 search.

Missing arguments died with IndexError, extra arguments were dropped,
non-integer windows/caps died with ValueError, an unsupported RATE or
BUDGET died with KeyError, and an empty m/W window silently reported
"none" for a search that never ran.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/fourth_order_lists/order3_capped_search.py"


class Order3CappedSearchArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120, cwd=PROBE.parent,
        )

    def test_invalid_arguments_refused(self):
        for args in [(),
                     ("2", "bls", "1", "1", "0", "0"),
                     ("2", "bls", "1", "1", "0", "0", "0", "EXTRA"),
                     ("x", "bls", "1", "1", "0", "0", "0"),
                     ("3", "bls", "1", "1", "0", "0", "0"),
                     ("2", "bogus", "1", "1", "0", "0", "0"),
                     ("2", "bls", "2", "1", "0", "0", "0"),
                     ("2", "bls", "1", "1", "1", "0", "0"),
                     ("2", "bls", "1", "1", "0", "0", "-1"),
                     ("2", "bls", "1", "1", "0", "0", "")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertNotEqual(result.returncode, 0, result.stdout)
                self.assertNotIn("Traceback", result.stderr)
                self.assertNotIn("command:", result.stdout)

    def test_valid_search_still_runs(self):
        result = self.run_probe("2", "bls", "1", "1", "0", "0", "0")
        self.assertEqual(result.returncode, 0, result.stderr)
        self.assertIn("rate 1/2 B=bls cap c=0:", result.stdout)


if __name__ == "__main__":
    unittest.main()
