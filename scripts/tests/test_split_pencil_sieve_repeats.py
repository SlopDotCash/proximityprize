"""Repeated-m validation for the split-pencil sieve.

``probe_split_pencil_two_adic_sieve.py 4 1 1`` ran the same sieve twice
and exited 0, and a non-numeric argument died with an int() traceback
instead of the usage refusal the other invalid domains get.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_split_pencil_two_adic_sieve.py"


class SplitPencilSieveRepeats(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=120,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_repeated_and_nonnumeric_refused(self):
        for args in [("4", "1", "1"), ("bogus", "1"), ("4", "bogus")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
