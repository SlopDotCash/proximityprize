"""Mu128 unit ellipsoid verifier argument validation.

The verifier built its ArgumentParser without allow_abbrev=False, so
argparse silently accepted unambiguous abbreviations of its long
options: ``--si`` ran as ``--single-anchor`` (switching the documented
two-anchor displacement census to the single-anchor check, with the
default squared radius changing from 126 to 127), ``--sh 3`` as
``--shifts 3``, ``--rev`` as ``--reverse-basis``, ``--f 1`` as
``--field 1``, ``--b 10`` as ``--bound 10``, and ``--h`` printed help.
A truncated or mistyped flag therefore ran a different computation
than the documented reproduction commands in
docs/research/proximity-gap/mu128-unit-ellipsoid-transfer.md instead
of reporting a usage error.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_mu128_unit_ellipsoid.py"


class Mu128UnitEllipsoidArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=300,
                              cwd=PROBE.parent)

    def test_abbreviated_arguments_refused(self):
        for args in [("--si",), ("--single",), ("--single-a",),
                     ("--sh", "3"), ("--shift", "3"),
                     ("--rev",), ("--reverse",),
                     ("--f", "1"), ("--fiel", "1"),
                     ("--b", "10"), ("--boun", "10"),
                     ("--d", "x.json"), ("--dat", "x.json"),
                     ("--h",), ("--he",), ("--hel",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2, result.stdout)
                self.assertEqual(result.stdout, '')
                self.assertIn("usage:", result.stderr)
                self.assertNotIn("Traceback", result.stderr)

    def test_help_still_works(self):
        for args in [("--help",), ("-h",)]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 0, result.stderr)
                self.assertIn("--reverse-basis", result.stdout)
                self.assertIn("--field", result.stdout)
                self.assertIn("--shifts", result.stdout)
                self.assertIn("--single-anchor", result.stdout)
                self.assertIn("--bound", result.stdout)


if __name__ == "__main__":
    unittest.main()
