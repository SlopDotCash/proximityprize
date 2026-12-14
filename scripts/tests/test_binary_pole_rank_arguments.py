"""Binary pole rank probe argument validation.

The probe built its ArgumentParser without allow_abbrev=False, so
argparse silently accepted unambiguous abbreviations of its only long
option: ``--p`` and ``--priv`` ran as ``--private`` (the slower
eight-BLS-anchor check), and ``--h`` printed help. A truncated or
mistyped flag therefore ran the documented reproduction in
docs/research/proximity-gap/binary-pole-rank.md
(``python3 -B scripts/probes/probe_binary_pole_rank.py --private``)
under a spelling the document never uses, instead of reporting a
usage error.
"""
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PROBE = ROOT / "scripts/probes/probe_binary_pole_rank.py"


class BinaryPoleRankArguments(unittest.TestCase):
    def run_probe(self, *args):
        return subprocess.run([sys.executable, str(PROBE), *args],
                              capture_output=True, text=True, timeout=300,
                              cwd=PROBE.parent)

    def test_abbreviated_arguments_refused(self):
        for args in [("--p",), ("--pr",), ("--priv",),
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
                self.assertIn("--private", result.stdout)


if __name__ == "__main__":
    unittest.main()
