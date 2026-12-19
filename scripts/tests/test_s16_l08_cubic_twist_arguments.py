"""s16_l08_cubic_twist argument validation.

Out-of-domain values used to print only the header and exit 0 having
checked no prime (``--count 0``, ``--lo`` >= ``--hi``, or a range with no
prime p == 1 (mod n)), run on a subgroup that is not mu_n (``--n`` not a
power of two), or report no depth rows (``--R`` < 2).  Validation runs
before the numpy import, so these cases need no numpy.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/s16_l08_cubic_twist.py"


class S16L08CubicTwistArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [("--count", "0"), ("--count", "-1"),
                     ("--lo", "2600", "--hi", "900"),
                     ("--lo", "900", "--hi", "900"),
                     ("--n", "24"), ("--n", "1"), ("--n", "0"),
                     ("--R", "1"), ("--R", "0"),
                     ("--n", "32", "--lo", "34", "--hi", "60"),
                     ("--coun", "12")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
