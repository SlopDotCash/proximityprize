"""Domain validation for the hdinf continuum LP probe.

rho is a code rate in (0, 1) and d a derivative order >= 1.
--ds 0 / --ds -1 swept a meaningless order and reported UNKNOWN with
exit 0; --rho 2 printed a negative delta then crashed.  Options a
command does not use were silently dropped (sweep --d 99 still swept
the --ds orders; validate ignored every option), and abbreviated
long options such as --r were accepted for --rho.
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

    def test_orphaned_and_abbreviated_options_refused(self):
        for args in [("sweep", "--d", "99", "--ds", "1",
                      "--hs", "0.5,0.25"),
                     ("solve", "--ds", "1,2", "--hs", "0.5,0.25"),
                     ("validate", "--rho", "0.25"),
                     ("validate", "--hs", "0.5,0.25"),
                     ("sweep", "--r", "0.25", "--ds", "1"),
                     ("solve", "--j", "4"),
                     ("--h",)]:
            with self.subTest(args=args):
                result = subprocess.run(
                    [sys.executable, str(PROBE), *args],
                    capture_output=True, text=True, timeout=60, cwd=ROOT,
                )
                self.assertEqual(result.returncode, 2, f"args={args}")
                self.assertEqual(result.stdout, "", f"args={args}")
                self.assertIn("usage:", result.stderr, f"args={args}")
                self.assertNotIn("Traceback", result.stderr,
                                 f"args={args}")


if __name__ == "__main__":
    unittest.main()
