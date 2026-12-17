"""Argument validation for the mu16 universal clique LP probe.

--start/--stop slice the selected cliques to optimize.  An empty slice
(e.g. --start 5 --stop 5) optimized nothing yet exited 0 with
results_by_line_count={} and any_strict_improvement=False, reading as
"no clique beats the three-line target" when none was ever checked.
A negative --start silently sliced from the end, and an unknown flag
such as --al silently optimized only the maximal cliques.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_rate_quarter_mu16_universal_clique_lp.py"


class Mu16CliqueLpArguments(unittest.TestCase):
    def test_empty_slice_and_unknown_arguments_refused(self):
        for args in [("--start", "5", "--stop", "5"),
                     ("--start", "-1"),
                     ("--start", "9999"),
                     ("--al",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertNotIn("any_strict_improvement", result.stdout)


if __name__ == "__main__":
    unittest.main()
