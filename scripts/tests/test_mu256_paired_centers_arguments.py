"""Argument validation for the mu256 paired-centers probe.

The probe imported python-flint at module top, so even ``--help``
and invalid arguments died with a ModuleNotFoundError traceback
where flint is absent, before argparse ever ran. Its parser also
accepted unambiguous abbreviations (``--job 2`` for the documented
``--jobs 2`` in docs/research/proximity-gap/mu256-antipodal-
collisions.md), and a non-positive ``--jobs`` raised an
ArithmeticError traceback instead of a usage error.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu256_paired_centers.py"


class Mu256PairedCentersArguments(unittest.TestCase):
    def run_probe(self, *args):
        # -S keeps site-packages (and any installed flint) off the
        # path, proving argument handling runs before flint is needed.
        return subprocess.run([sys.executable, "-S", str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_abbreviated_and_invalid_arguments_refused(self):
        for args in [("--f", "1"), ("--fi", "1"), ("--c", "rectangle"),
                     ("--j", "2"), ("--job", "2"),
                     ("--h",), ("--he",), ("--hel",),
                     ("--jobs", "0"), ("--jobs", "-1"),
                     ("--jobs", "1_0"), ("--jobs", "+1"),
                     ("--jobs", " 1"), ("--field", "١"),
                     ("--field", "3"), ("--case", "bogus")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works_without_flint(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                for option in ("--field", "--case", "--jobs"):
                    self.assertIn(option, result.stdout)
                self.assertNotIn("Traceback", result.stderr)


if __name__ == "__main__":
    unittest.main()
