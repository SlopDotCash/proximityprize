"""Beta-argument handling for the Johnson budget ladder.

Duplicate --search betas repeated the whole search, and a bogus
beta trace-backed.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_johnson_budget_ladder.py"


class JohnsonBudgetBetas(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run([sys.executable, str(PROBE), *args],
                                capture_output=True, text=True, timeout=120)
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_duplicate_and_bogus_betas_refused(self):
        for args in [("--search", "2", "2"), ("--search", "bogus"),
                     ("--search", "2", "bogus")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
