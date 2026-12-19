"""probe_norm_band_bruteforce argument validation.

Out-of-domain values used to produce a false rigidity threshold instead of
usage errors: ``--W -1``/``--W 0`` left an empty (or zero-only) coefficient
box so z=1 was reported rigid, ``--which 0`` silently returned the first
prime instead of the k-th, and ``--nu 0`` made the generator search loop
forever.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_norm_band_bruteforce.py"


class ProbeNormBandBruteforceArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=60,
                              cwd=PROBE.parent)

    def test_out_of_domain_arguments_refused(self):
        for args in [("--nu", "4", "--W", "-1"), ("--nu", "4", "--W", "0"),
                     ("--nu", "4", "--which", "0"),
                     ("--nu", "4", "--which", "-2"),
                     ("--nu", "0"), ("--nu", "-1"),
                     ("--nu", "4", "--bits", "0")]:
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
