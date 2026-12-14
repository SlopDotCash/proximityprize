"""Empty-census validation for the #466 depth-anomaly census.

Cells are n in (4, 8, 16, 32) up to --nmax and depths r = 2..--rmax.
--nmax below 4 or --rmax below 2 selects no cells at all, yet the probe
printed "DC violations: 0 (expected 0 ...)" and exited 0, so an empty
census read as DCEnergyBound holding.  A negative --random silently
dropped the random control subsets the caller asked for.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_466_depth_anomaly_census.py"


class DepthAnomalyArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("DC violations", result.stdout, f"args={args}")

    def test_empty_census_refused(self):
        for args in [("--nmax", "0"), ("--nmax", "3", "--rmax", "6"),
                     ("--nmax", "16", "--rmax", "1"),
                     ("--nmax", "4", "--rmax", "2", "--random", "-1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)

    def test_abbreviated_long_options_refused(self):
        for args in [("--nm", "4", "--rmax", "2"),
                     ("--n", "4", "--rmax", "2"),
                     ("--nmax", "4", "--rm", "2"),
                     ("--nmax", "4", "--rmax", "2", "--ra", "0")]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60,
                )
                self.assertNotEqual(result.returncode, 0, f"args={args}")
                self.assertIn("unrecognized arguments", result.stderr,
                              f"args={args}")
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertNotIn("Traceback", result.stderr, f"args={args}")


if __name__ == "__main__":
    unittest.main()
