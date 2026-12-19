"""s16_l08_periods argument validation.

Out-of-domain values used to exit 0 having scanned nothing (no
``--cell`` and no ``--validate``), crash with a traceback (``--R`` < 2
leaves depths 2..R empty for ``max()``; ``--jobs`` < 1 dies inside
``Pool()``; a malformed ``--cell`` spec or a count below 1), or scan
a subgroup that is not mu_n (``--cell`` n not a power of two, so
eta_c is not the real period the header claims).  Validation runs
before the numpy import, so these cases need no numpy.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/s16_l08_periods.py"


class S16L08PeriodsArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [(),
                     ("--R", "1", "--cell", "64:31:60"),
                     ("--R", "0", "--cell", "64:31:60"),
                     ("--jobs", "0", "--cell", "64:31:60"),
                     ("--jobs", "-1", "--cell", "64:31:60"),
                     ("--cell", "24:31:60"),
                     ("--cell", "1:31:60"),
                     ("--cell", "64:32:60"),
                     ("--cell", "64:6:60"),
                     ("--cell", "64:31:0"),
                     ("--cell", "64:31"),
                     ("--cell", "64:31:60:9"),
                     ("--cell", "n:bits:count")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
