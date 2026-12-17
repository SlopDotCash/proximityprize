"""Domain validation for the spectral cap search.

The search is over spectral caps at derivative order d and rate
1/rate with n = 2^nexp, k = n/rate.  --d 0 reported a BEST threshold
for the singleton cap in N^0, and --rate 3 truncated k = n//3 while
labelling the run rate 1/3.  A zero entry in --ms crashed mid-trend.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdspec_search.py"


class HdspecSearchArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("BEST", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def assert_refused_cleanly(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertEqual(result.returncode, 2, f"args={args}")
        self.assertEqual(result.stdout, "", f"args={args}")
        self.assertIn("usage:", result.stderr, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_orphaned_and_abbreviated_options_refused(self):
        # Options a command never reads used to be silently dropped:
        # `scan --ms 999 --nexp 6 --m 8 --rounds 1` printed BEST and
        # exited 0, and `selftest --d 99` passed untouched.
        for args in [("selftest", "--d", "99"),
                     ("scan", "--ms", "999", "--nexp", "6",
                      "--m", "8", "--rounds", "1"),
                     ("trend", "--m", "8"),
                     ("paramtrend", "--rounds", "1"),
                     ("param2", "--ms", "32,48"),
                     ("scan", "--ro", "1", "--nexp", "6", "--m", "8"),
                     ("scan", "--ra", "2", "--nexp", "6", "--m", "8",
                      "--rounds", "1"),
                     ("scan", "--n", "6", "--m", "8", "--rounds", "1"),
                     ("--h",)]:
            with self.subTest(args=args):
                self.assert_refused_cleanly(*args)

    def test_off_domain_scan_refused(self):
        for args in [("scan", "--d", "0", "--rounds", "0"),
                     ("scan", "--rate", "3", "--rounds", "0"),
                     ("scan", "--m", "0", "--rounds", "0"),
                     ("trend", "--ms", "0", "--rounds", "0"),
                     ("scan", "--rounds", "-1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
