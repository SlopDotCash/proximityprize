"""Domain validation for the hdinf cap search.

The search is over downsets of N^d at a prize rate 1/rate with
n = 2^nexp and k = n/rate.  --d 0 searched the singleton cap and
reported a BEST threshold (and saved it as a cap result file);
--rate 3 truncated k = n//3 while still labelling the run rate 1/3.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdinf_cap_search.py"


class HdinfCapSearchArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("BEST", result.stdout, f"args={args}")

    def test_off_domain_scan_refused(self):
        for args in [("scan", "--d", "0", "--rounds", "0"),
                     ("scan", "--rate", "3", "--rounds", "0"),
                     ("scan", "--m", "0", "--rounds", "0"),
                     ("scan", "--rounds", "-1")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
