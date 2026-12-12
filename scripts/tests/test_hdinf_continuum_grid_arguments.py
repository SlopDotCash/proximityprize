"""Grid-argument validation for the hdinf continuum LP probe.

``--ds ''`` died with an int() traceback, ``--hs nan`` and
``--jmax nan`` trace-backed from the grid construction, and a single
or repeated ``--hs`` spacing crashed in the two-grid Richardson
extrapolation (IndexError / ZeroDivisionError) only after the
expensive grid search had already run.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdinf_continuum_lp.py"


class HdinfContinuumGridArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=180,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_invalid_arguments_refused_cleanly(self):
        for args in [("solve", "--ds", ""),
                     ("solve", "--hs", "nan,0.01"),
                     ("solve", "--jmax", "nan"),
                     ("solve", "--jmax", "0"),
                     ("solve", "--hs", "0.02"),
                     ("solve", "--hs", "0.02,0.02"),
                     ("sweep", "--ds", "1,1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
