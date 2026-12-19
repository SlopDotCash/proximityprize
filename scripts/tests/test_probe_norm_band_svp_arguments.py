"""probe_norm_band_svp argument validation.

Out-of-domain values used to produce false certificates instead of usage
errors: ``--W -1`` made the rigidity test vacuous (``best_linf > W`` always
true), ``--which 0`` silently returned the first prime instead of the k-th,
and a negative ``--zmax`` scanned nothing yet exited 0. A ``--zmax`` above the
code length ``m`` certified a vacuous BCH distance above ``m`` from a scan that
examined no minors.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_norm_band_svp.py"


class ProbeNormBandSvpArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        base = ["--nu", "4", "--bits", "8"]
        for extra in [("--W", "-1"), ("--W", "0"), ("--which", "0"),
                      ("--which", "-2"), ("--zmax", "-5"),
                      ("--zmax", "12", "--check-bch"), ("--zmax", "12")]:
            with self.subTest(extra=extra):
                result = self.run_probe(*base, *extra)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")
                self.assertIn("usage:", result.stderr)
        for args in [("--nu", "0", "--bits", "8"),
                     ("--nu", "4", "--bits", "0"),
                     ("--nu", "-1", "--bits", "8")]:
            with self.subTest(args=args):
                result = self.run_probe(*args)
                self.assertEqual(result.returncode, 2)
                self.assertEqual(result.stdout, "")

    def test_help_still_works(self):
        result = self.run_probe("--help")
        self.assertEqual(result.returncode, 0)
        self.assertIn("usage:", result.stdout)


if __name__ == "__main__":
    unittest.main()
