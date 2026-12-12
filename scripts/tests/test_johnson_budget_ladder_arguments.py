"""Argument validation for the Johnson budget ladder probe.

Accepted forms: no arguments (verify + ceilings) or
--search BETA... with beta >= 0.  An unknown argument fell through to
the default report, and --search with no beta (or a negative beta)
printed the default table / "no certificate found" with exit 0, so a
mistyped search read as a completed one.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_johnson_budget_ladder.py"


class JohnsonBudgetLadderArguments(unittest.TestCase):
    def test_unknown_or_empty_search_refused(self):
        for args in [("bogus",), ("--search",), ("--search", "-5")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(result.returncode, 0, f"args={args}")
                self.assertNotIn("Safe error counts", result.stdout)
                self.assertNotIn("no certificate found", result.stdout)


if __name__ == "__main__":
    unittest.main()
