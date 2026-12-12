"""Domain validation for the hdinf continuum LP probe.

rho is a code rate in (0, 1) and d a derivative order >= 1.
--ds 0 / --ds -1 swept a meaningless order and reported UNKNOWN with
exit 0; --rho 2 printed a negative delta then crashed.
"""

import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/hdinf_continuum_lp.py"


class HdinfContinuumArguments(unittest.TestCase):
    def assert_refused(self, *args):
        result = subprocess.run(
            [sys.executable, str(PROBE), *args],
            capture_output=True, text=True, timeout=60, cwd=ROOT,
        )
        self.assertNotEqual(result.returncode, 0, f"args={args}")
        self.assertNotIn("UNKNOWN", result.stdout, f"args={args}")
        self.assertNotIn("Traceback", result.stderr, f"args={args}")

    def test_off_domain_sweep_refused(self):
        for args in [("sweep", "--ds", "0", "--hs", "0.02"),
                     ("sweep", "--ds=-1", "--hs", "0.02"),
                     ("sweep", "--rho", "2", "--ds", "1", "--hs", "0.02"),
                     ("sweep", "--rho", "0", "--ds", "1", "--hs", "0.02"),
                     ("solve", "--d", "0", "--hs", "0.02"),
                     ("sweep", "--ds", "1", "--hs", "0")]:
            with self.subTest(args=args):
                self.assert_refused(*args)


if __name__ == "__main__":
    unittest.main()
